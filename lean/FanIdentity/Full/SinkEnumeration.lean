import FanIdentity.Full.GraphRouting
import FanIdentity.Full.RowLabelBounds
import FanIdentity.Full.ExitEnumeration

noncomputable section
namespace FanIdentity.Full.GraphRouting

open scoped BigOperators
open FlagDeterminants SweepPaths
attribute [local instance] Classical.propDecidable

variable {k n : Nat} {α : Fin (k + 1) → Nat}

abbrev Sink (α : Fin (k + 1) → Nat) := Sinks (Domain (n := n) α) (Codomain α)

theorem exit_mass (hmass : ∑ t : Fin (k + 1), α t = n) :
    ∑ t : Fin k, rightAlpha α t = n - firstAlpha α := by
  rw [Fin.sum_univ_succ] at hmass
  change firstAlpha α + ∑ t : Fin k, rightAlpha α t = n at hmass
  omega

def sinkLabel (hmass : ∑ t : Fin (k + 1), α t = n)
    (i : Fin (n - firstAlpha α)) : Fin k × Nat :=
  rowLabels (rightAlpha α) (exit_mass hmass) i

theorem sinkLabel_bound (hmass : ∑ t : Fin (k + 1), α t = n)
    (i : Fin (n - firstAlpha α)) :
    (sinkLabel hmass i).2 < rightAlpha α (sinkLabel hmass i).1 :=
  rowLabels_bound _ _ _

theorem sinkLabel_lt_size (hmass : ∑ t : Fin (k + 1), α t = n)
    (i : Fin (n - firstAlpha α)) : (sinkLabel hmass i).2 < n := by
  have hb := sinkLabel_bound hmass i
  have ht : rightAlpha α (sinkLabel hmass i).1 ≤ ∑ t : Fin k, rightAlpha α t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [exit_mass hmass] at ht
  omega

/-- The literal physical diagonal vertex selected by one canonical exit row. -/
def sinkVertex (hmass : ∑ t : Fin (k + 1), α t = n)
    (i : Fin (n - firstAlpha α)) : Black k n :=
  ((sinkLabel hmass i).1,
    ⟨(sinkLabel hmass i).2, sinkLabel_lt_size hmass i⟩,
    ⟨(sinkLabel hmass i).2, sinkLabel_lt_size hmass i⟩)

def sinkOfIndex (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n)
    (i : Fin (n - firstAlpha α)) : Sink (n := n) α := by
  refine ⟨topologicalIndex (sinkVertex hmass i), ?_⟩
  change splitBlack α (topologicalEquiv.symm (topologicalEquiv (sinkVertex hmass i))) ∧
    ¬referenceActive α (topologicalEquiv.symm (topologicalEquiv (sinkVertex hmass i)))
  rw [Equiv.symm_apply_apply]
  exact (active_only_exits hk ha _).mpr ⟨rfl, sinkLabel_bound hmass i⟩

@[simp] theorem sinkOfIndex_physical (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n) (i : Fin (n - firstAlpha α)) :
    topologicalEquiv.symm (sinkOfIndex hk ha hmass i).val = sinkVertex hmass i := by
  exact topologicalEquiv.symm_apply_apply _

theorem sinkOfIndex_injective (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n) :
    Function.Injective (sinkOfIndex hk ha hmass) := by
  intro i j hij
  apply rowLabels_injective (rightAlpha α) (exit_mass hmass)
  have he := congrArg (fun s : Sink (n := n) α => topologicalEquiv.symm s.val) hij
  simp only [sinkOfIndex_physical] at he
  apply Prod.ext
  · exact congrArg (fun b : Black k n => b.1) he
  · exact congrArg (fun b : Black k n => b.2.2.val) he

theorem sinkOfIndex_surjective (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n) :
    Function.Surjective (sinkOfIndex hk ha hmass) := by
  intro s
  let b := topologicalEquiv.symm s.val
  have hb := (active_only_exits hk ha b).mp s.property
  obtain ⟨i, hi⟩ := rowLabels_surjective_valid (rightAlpha α) (exit_mass hmass)
    b.1 b.2.2.val hb.2
  refine ⟨i, ?_⟩
  apply Subtype.ext
  apply topologicalEquiv.symm.injective
  rw [sinkOfIndex_physical]
  change sinkVertex hmass i = b
  apply black_label_ext
  · exact congrArg (fun z : Fin k × Nat => z.1) hi
  · change (sinkLabel hmass i).2 = b.2.1.val
    have hv := congrArg Prod.snd hi
    exact hv.trans (congrArg Fin.val hb.1.symm)
  · exact congrArg Prod.snd hi

/-- The canonical stage-by-stage, increasing-port exit enumeration is
a bijection onto the actual split-graph sinks. -/
def sinkEquiv (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n) :
    Fin (n - firstAlpha α) ≃ Sink (n := n) α :=
  Equiv.ofBijective (sinkOfIndex hk ha hmass)
    ⟨sinkOfIndex_injective hk ha hmass, sinkOfIndex_surjective hk ha hmass⟩

theorem sinkLabels_ordered (hmass : ∑ t : Fin (k + 1), α t = n)
    {i j : Fin (n - firstAlpha α)} (hij : i < j) :
    MultiExitOrder.Before (sinkLabel hmass i).1.val (sinkLabel hmass i).2
      (sinkLabel hmass j).1.val (sinkLabel hmass j).2 := by
  have hp := MultiExitOrder.exitRows_pairwise (rightAlpha α)
  unfold MultiExitOrder.exitRows at hp
  rw [stackRows_ofFn_labels _ _ (exit_mass hmass)] at hp
  exact List.pairwise_ofFn.mp hp hij

theorem sinkEquiv_ordered (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n)
    {i j : Fin (n - firstAlpha α)} (hij : i < j) :
    MultiExitOrder.Before
      (topologicalEquiv.symm (sinkEquiv hk ha hmass i).val).1.val
      (topologicalEquiv.symm (sinkEquiv hk ha hmass i).val).2.2.val
      (topologicalEquiv.symm (sinkEquiv hk ha hmass j).val).1.val
      (topologicalEquiv.symm (sinkEquiv hk ha hmass j).val).2.2.val := by
  change MultiExitOrder.Before
    (topologicalEquiv.symm (sinkOfIndex hk ha hmass i).val).1.val
    (topologicalEquiv.symm (sinkOfIndex hk ha hmass i).val).2.2.val
    (topologicalEquiv.symm (sinkOfIndex hk ha hmass j).val).1.val
    (topologicalEquiv.symm (sinkOfIndex hk ha hmass j).val).2.2.val
  rw [sinkOfIndex_physical, sinkOfIndex_physical]
  exact sinkLabels_ordered hmass hij

/-- The canonical order-preserving correspondence of actual source and
sink subtypes, independent of any particular matching. -/
def canonicalEndpoint (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n) :
    Source (n := n) α ≃ Sink (n := n) α :=
  (sourceEquiv hk ha).symm.trans (sinkEquiv hk ha hmass)

@[simp] theorem canonicalEndpoint_sourceEquiv (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α)
    (hmass : ∑ t : Fin (k + 1), α t = n) (i : Fin (n - firstAlpha α)) :
    canonicalEndpoint hk ha hmass (sourceEquiv hk ha i) = sinkOfIndex hk ha hmass i := by
  simp only [canonicalEndpoint, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end FanIdentity.Full.GraphRouting
