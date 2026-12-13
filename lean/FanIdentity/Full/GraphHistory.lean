import FanIdentity.Full.GraphNetwork
import FanIdentity.Full.GraphRouting
import FanIdentity.Full.SweepRestricted

/-! Exact matching / legal full-network history bijection, retaining the
actual local graph condition throughout. -/
noncomputable section
namespace FanIdentity.Full.GraphHistory
open SweepPaths GraphRouting
attribute [local instance] Classical.propDecidable
variable {k n : Nat} {α : Fin (k+1) → Nat}

abbrev RawFlow (α : Fin (k+1) → Nat) :=
  {b : Black k n // referenceActive α b} ≃ {b : Black k n // splitBlack α b}
abbrev OrderedRawFlow (α : Fin (k+1) → Nat) :=
  {v : Fin (k*(n*n)) // Domain α v} ≃ {v : Fin (k*(n*n)) // Codomain α v}

def reindexFlow (α : Fin (k+1) → Nat) : RawFlow (n:=n) α ≃ OrderedRawFlow (n:=n) α :=
  (orderedMaskEquiv (referenceActive α)).equivCongr (orderedMaskEquiv (splitBlack α))

@[simp] theorem reindexFlow_apply (f : RawFlow (n:=n) α) (v : {v // Domain (n:=n) α v}) :
    (reindexFlow α f v).val =
      topologicalIndex (f ((orderedMaskEquiv (referenceActive α)).symm v)).val := rfl

@[simp] theorem reindexFlow_physical (f : RawFlow (n:=n) α) (v : {v // Domain (n:=n) α v}) :
    topologicalEquiv.symm (reindexFlow α f v).val =
      (f ((orderedMaskEquiv (referenceActive α)).symm v)).val := by
  rw [reindexFlow_apply]
  exact topologicalEquiv.symm_apply_apply _

theorem reindex_flow_legal (f : ContractedFlows (n:=n) α) :
    FlowUses GraphNetwork.Edge (reindexFlow α f.val) := by
  intro v hne
  let b := (orderedMaskEquiv (referenceActive α)).symm v
  have hbe : topologicalIndex b.val=v.val :=
    congrArg Subtype.val ((orderedMaskEquiv (referenceActive α)).apply_symm_apply v)
  have hn : (f.val b).val≠b.val := by
    intro he
    apply hne
    rw [reindexFlow_apply,he,hbe]
  have hs := (f.property b).resolve_left hn
  change GraphNetwork.PhysicalEdge (topologicalEquiv.symm v.val)
    (topologicalEquiv.symm (reindexFlow α f.val v).val)
  rw [reindexFlow_physical]
  exact ⟨GraphNetwork.reference_valid b.property,(f.val b).property.1,hs⟩

theorem reindex_flow_forward (f : ContractedFlows (n:=n) α)
    (v : {v // Domain (n:=n) α v}) (hne : (reindexFlow α f.val v).val≠v.val) :
    v.val < (reindexFlow α f.val v).val :=
  GraphNetwork.edge_forward _ _ (reindex_flow_legal f v hne)

def LegalFlows (α : Fin (k+1) → Nat) :=
  {f : OrderedFlows (Domain (n:=n) α) (Codomain α) // FlowUses GraphNetwork.Edge f.val}

def legalFlowToContracted (f : LegalFlows (n:=n) α) : ContractedFlows (n:=n) α := by
  let g := (reindexFlow α).symm f.val.val
  refine ⟨g,?_⟩
  intro b
  by_cases he : (g b).val=b.val
  · exact Or.inl he
  · right
    let v := orderedMaskEquiv (referenceActive α) b
    have hfg : reindexFlow α g=f.val.val := (reindexFlow α).apply_symm_apply f.val.val
    have hne : (f.val.val v).val≠v.val := by
      rw [←hfg,reindexFlow_apply]
      change topologicalIndex (g ((orderedMaskEquiv (referenceActive α)).symm
        ((orderedMaskEquiv (referenceActive α)) b))).val ≠ topologicalIndex b.val
      rw [Equiv.symm_apply_apply]
      exact fun h => he (topologicalIndex_injective h)
    have hs := f.property v hne
    change GraphNetwork.PhysicalEdge (topologicalEquiv.symm v.val)
      (topologicalEquiv.symm (f.val.val v).val) at hs
    rw [←hfg,reindexFlow_physical] at hs
    have hh := hs.2.2
    simp only [v,Equiv.symm_apply_apply] at hh
    change networkStep (topologicalEquiv.symm (topologicalEquiv b.val)) (g b).val at hh
    simpa only [Equiv.symm_apply_apply] using hh

/-- Reindexing retains precisely the actual network edge condition. -/
def contractedLegalFlowEquiv (α : Fin (k+1) → Nat) :
    ContractedFlows (n:=n) α ≃ LegalFlows (n:=n) α where
  toFun f := ⟨⟨reindexFlow α f.val,reindex_flow_forward f⟩,reindex_flow_legal f⟩
  invFun := legalFlowToContracted
  left_inv f := Subtype.ext ((reindexFlow α).symm_apply_apply f.val)
  right_inv f := Subtype.ext (Subtype.ext ((reindexFlow α).apply_symm_apply f.val.val))

abbrev LegalHistories (α : Fin (k+1) → Nat) :=
  {H : History (Domain (n:=n) α) (Codomain α) //
    SweepNetwork.Legal (Domain α) (Codomain α) GraphNetwork.Edge H}

/-- Actual split-graph matchings are in exact bijection with collision-free
full-network sweep histories, including both inverse constructions. -/
def matchingHistoryEquiv (α : Fin (k+1) → Nat) :
    SplitMatchings (n:=n) α ≃ LegalHistories (n:=n) α :=
  (matchingContractedEquiv α).trans ((contractedLegalFlowEquiv α).trans
    (restrictedFlowHistoryEquiv GraphNetwork.Edge))

@[simp] theorem matchingHistoryEquiv_apply (M : SplitMatchings (n:=n) α) :
    (matchingHistoryEquiv α M).val=GraphRouting.history M := rfl


def sinkVertex (v : Sinks (Domain (n:=n) α) (Codomain α)) : Black k n :=
  topologicalEquiv.symm v.val

/-- Physical coordinates of the final abstract sweep sink. -/
theorem exitVertex_eq_finish (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    GraphRouting.exitVertex M s=sinkVertex ((GraphRouting.history M).finish s) := by
  unfold GraphRouting.exitVertex GraphRouting.state sinkVertex
  rw [(GraphRouting.history M).finish_state]

theorem exit_port_eq_finish (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    outputPort M (exitStage M s).val s=
      (sinkVertex ((GraphRouting.history M).finish s)).2.2.val := by
  unfold outputPort
  rw [panelEnd_at_exit hk ha,exitVertex_eq_finish]
  have hf := (active_only_exits hk ha
    (sinkVertex ((GraphRouting.history M).finish s))).mp ((GraphRouting.history M).finish s).property
  exact congrArg Fin.val hf.1

/-- Actual matching endpoints, written directly in the sink coordinate
system used to order the matrix rows. -/
theorem matching_finish_ordered (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) {i j : Fin (n-firstAlpha α)} (hij : i<j) :
    MultiExitOrder.Before
      (sinkVertex ((GraphRouting.history M).finish (sourceEquiv hk ha i))).1.val
      (sinkVertex ((GraphRouting.history M).finish (sourceEquiv hk ha i))).2.2.val
      (sinkVertex ((GraphRouting.history M).finish (sourceEquiv hk ha j))).1.val
      (sinkVertex ((GraphRouting.history M).finish (sourceEquiv hk ha j))).2.2.val := by
  have h := canonical_exits_ordered hk ha M hij
  rw [exit_port_eq_finish hk ha,exit_port_eq_finish hk ha] at h
  simpa only [exitStage,exitVertex_eq_finish] using h

/-- Any lexicographically ordered boundary equivalence is the endpoint
map of every actual matching. Thus the endpoint permutation is identity. -/
theorem matching_finish_eq_of_ordered (hk : 2≤k) (ha : 1≤firstAlpha α)
    (e : Source (n:=n) α ≃ Sinks (Domain α) (Codomain α))
    (he : ∀i j : Fin (n-firstAlpha α), i<j →
      MultiExitOrder.Before (sinkVertex (e (sourceEquiv hk ha i))).1.val
        (sinkVertex (e (sourceEquiv hk ha i))).2.2.val
        (sinkVertex (e (sourceEquiv hk ha j))).1.val
        (sinkVertex (e (sourceEquiv hk ha j))).2.2.val)
    (M : SplitMatchings (n:=n) α) : (GraphRouting.history M).finish=e := by
  let σ : Fin (n-firstAlpha α) ≃ Fin (n-firstAlpha α) :=
    (sourceEquiv hk ha).trans ((GraphRouting.history M).finish.trans
      (e.symm.trans (sourceEquiv hk ha).symm))
  have hs : ∀i, e (sourceEquiv hk ha (σ i))=(GraphRouting.history M).finish (sourceEquiv hk ha i) := by
    intro i
    simp only [σ,Equiv.trans_apply,Equiv.apply_symm_apply]
  have hm : StrictMono σ := by
    intro i j hij
    have ho := matching_finish_ordered hk ha M hij
    rw [←hs i,←hs j] at ho
    by_contra hnot
    have hle : σ j≤σ i := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact MultiExitOrder.before_asymm ho (he _ _ hlt)
    · rw [heq] at ho
      unfold MultiExitOrder.Before at ho
      omega
  have hid := MultiExitOrder.strictMono_fin_identity σ hm
  apply Equiv.ext
  intro s
  obtain ⟨i,rfl⟩ := (sourceEquiv hk ha).surjective s
  simpa only [hid] using (hs i).symm

/-- Every legal full-network history has the canonical ordered endpoint
map. The proof transports it to an actual matching, and uses the proved
geometric panel ordering rather than assuming an endpoint certificate. -/
theorem legal_finish_eq_of_ordered (hk : 2≤k) (ha : 1≤firstAlpha α)
    (e : Source (n:=n) α ≃ Sinks (Domain α) (Codomain α))
    (he : ∀i j : Fin (n-firstAlpha α), i<j →
      MultiExitOrder.Before (sinkVertex (e (sourceEquiv hk ha i))).1.val
        (sinkVertex (e (sourceEquiv hk ha i))).2.2.val
        (sinkVertex (e (sourceEquiv hk ha j))).1.val
        (sinkVertex (e (sourceEquiv hk ha j))).2.2.val)
    (H : History (Domain (n:=n) α) (Codomain α))
    (hH : SweepNetwork.Legal (Domain α) (Codomain α) GraphNetwork.Edge H) : H.finish=e := by
  let M := (matchingHistoryEquiv α).symm ⟨H,hH⟩
  have hMH : GraphRouting.history M=H :=
    congrArg Subtype.val ((matchingHistoryEquiv α).apply_symm_apply ⟨H,hH⟩)
  rw [←hMH]
  exact matching_finish_eq_of_ordered hk ha e he M

/-- In particular, all actual matchings induce the same boundary map. -/
theorem matching_finish_unique (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M N : SplitMatchings (n:=n) α) :
    (GraphRouting.history M).finish=(GraphRouting.history N).finish :=
  matching_finish_eq_of_ordered hk ha (GraphRouting.history N).finish
    (fun _ _ hij => matching_finish_ordered hk ha N hij) M

end FanIdentity.Full.GraphHistory
