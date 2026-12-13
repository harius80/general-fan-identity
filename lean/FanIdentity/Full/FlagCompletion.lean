import FanIdentity.Full.ExponentialFlags
import FanIdentity.Full.MatchingCompletion

noncomputable section
namespace FanIdentity.Full

open scoped BigOperators Topology
open Matrix FlagDeterminants TriangularNetwork Filter

/-- The literal ungauged determinant for paths entering on the first side
and exiting in the prescribed blocks on the successive sides. -/
def targetPathDeterminant (k n : Nat) (a : Nat → Nat)
    (x : Nat → Nat → Nat → ℝˣ) : ℝ :=
  flagDet (fun (t : Fin k) b (c : Fin (n - a 0)) =>
    matrixRows (frame (fun t => panelMatrix n (x t)) (t.val + 1)) b
      ⟨a 0 + c.val, by have := c.isLt; omega⟩)
    (fun t => a (t.val + 1))

theorem edgePrefix_eq_range (n r : Nat) (Q : Nat → ℝ) (hr : r ≤ n) :
    edgePrefix n r Q = ∑ j ∈ Finset.range r, Q (j + 1) := by
  unfold edgePrefix
  have hsub : Finset.range (r + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (by
    intro j hj hjr
    have hge : r + 1 ≤ j := by simpa only [Finset.mem_range, not_lt] using hjr
    simp [show ¬ (1 ≤ j ∧ j ≤ r) by omega])]
  rw [Finset.sum_range_succ']
  simp only [show ¬1 ≤ (0 : Nat) by omega, false_and, ↓reduceIte, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr := Finset.mem_range.mp hj
  simp [show 1 ≤ j + 1 by omega, show j + 1 ≤ r by omega]

theorem edgeNormalization_exp_factor (m l r : Nat) (a : Nat → Nat)
    (Q : Nat → Nat → ℝ) (ε : ℝ) (ha0 : a 0 = l)
    (ha : ∀ t, t < m + 2 → a (t + 1) ≤ l + r) :
    Real.exp (Q 0 (l + r) / ε) *
      ((∏ t : Fin (m + 2), ∏ b : Fin (a (t.val + 1)),
          Real.exp (Q (t.val + 1) (b.val + 1) / ε)) /
        (∏ c : Fin r, Real.exp (Q 0 (l + c.val + 1) / ε))) =
      Real.exp (edgeNormalization m (l + r) a Q / ε) := by
  have hnorm : edgeNormalization m (l + r) a Q =
      Q 0 (l + r) +
        (∑ t : Fin (m + 2), ∑ b : Fin (a (t.val + 1)), Q (t.val + 1) (b.val + 1)) -
        (∑ c : Fin r, Q 0 (l + c.val + 1)) := by
    unfold edgeNormalization
    rw [edgePrefix_eq_range _ _ _ (by omega), ha0,
      edgePrefix_eq_range _ _ _ (by omega), Finset.sum_range_add (fun j => Q 0 (j + 1)) l r]
    have hinner (t : Nat) :
        (∑ b : Fin (a (t + 1)), Q (t + 1) (b.val + 1)) =
        ∑ b ∈ Finset.range (a (t + 1)), Q (t + 1) (b + 1) :=
      Fin.sum_univ_eq_sum_range (fun b => Q (t + 1) (b + 1)) _
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun t => ∑ b ∈ Finset.range (a (t + 1)), Q (t + 1) (b + 1)),
      Fin.sum_univ_eq_sum_range (fun c => Q 0 (l + c + 1))]
    have hm : (∑ t ∈ Finset.range (m + 2), edgePrefix (l + r) (a (t + 1)) (Q (t + 1))) =
        ∑ t ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (a (t + 1)), Q (t + 1) (b + 1) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact edgePrefix_eq_range _ _ _ (ha t (Finset.mem_range.mp ht))
    rw [hm]
    ring
  rw [hnorm]
  simp only [add_div, sub_div, Finset.sum_div, Real.exp_add, Real.exp_sub, Real.exp_sum]
  ring

/-- The concrete target formula, with the geometric normalization exponent
used by the actual matching graph. -/
theorem exponentialFlag_target_formula (m n : Nat) (a : Nat → Nat)
    (h : IntegerPoint → ℝ) (ε : ℝ)
    (hsum : (∑ i ∈ Finset.range (m + 3), a i) = n) :
    exponentialFlag (m + 2) n h ε (targetPoint (m + 2) a) =
      Real.exp (edgeNormalization m n a (fun t j => h (fanSpokePoint n t j)) / ε) *
        targetPathDeterminant (m + 2) n a (exponentialPanels n h ε) := by
  have hsum' : a 0 + ∑ t : Fin (m + 2), a (t.val + 1) = n := by
    rw [Fin.sum_univ_eq_sum_range (fun t => a (t + 1))]
    simpa only [Finset.sum_range_succ', add_comm] using hsum
  let r := ∑ t : Fin (m + 2), a (t.val + 1)
  have hn : n = a 0 + r := hsum'.symm
  clear hsum hsum'
  subst n
  have hex := concreteFlag_target_extraction (k := m + 2) (l := a 0) (r := r)
    (exponentialPanels (a 0 + r) h ε) (exponentialSpokes (a 0 + r) h ε)
    (exponentialPanels_left _ _ _) (exponentialPanels_right _ _ _)
    (targetPoint (m + 2) a) (targetPoint_zero _ _)
    (fun t : Fin (m + 3) => a t.val)
    (by intro t; simp only [targetPoint_succ (m + 2) a t.val (by have := t.isLt; omega), Int.toNat_natCast])
    rfl rfl
  change exponentialFlag (m + 2) (a 0 + r) h ε (targetPoint (m + 2) a) = _ at hex
  rw [hex]
  have hcoef := edgeNormalization_exp_factor m (a 0) r a
    (fun t j => h (fanSpokePoint (a 0 + r) t j)) ε rfl (by
      intro t ht
      have hle : a (t + 1) ≤ r := by
        exact Finset.single_le_sum (fun i _ => Nat.zero_le (a (i.val + 1)))
          (Finset.mem_univ (⟨t, ht⟩ : Fin (m + 2)))
      omega)
  simp only [exponentialSpokes, expUnit_coe] at hex ⊢
  dsimp only at hcoef
  simp only [Fin.val_succ] at hex ⊢
  rw [← hcoef]
  congr 1
  unfold targetPathDeterminant
  congr 1
  · exact (Nat.add_sub_cancel_left (a 0) r).symm
  · apply Function.hfunext rfl
    intro t t' ht
    cases eq_of_heq ht
    apply Function.hfunext rfl
    intro b b' hb
    cases eq_of_heq hb
    apply (Fin.heq_fun_iff (Nat.add_sub_cancel_left (a 0) r).symm).mpr
    intro c
    rfl

/-- Assembly with only the concrete multi-exit path/matching identity left
as an input. All flag, recurrence, boundary, positivity, normalization, and
tropical-limit inputs are instantiated by the actual constructions. -/
theorem fan_identity_of_path_partition (m n : Nat) (a : Nat → Nat)
    (h : IntegerPoint → ℝ)
    (hsum : (∑ i ∈ Finset.range (m + 3), a i) = n)
    (hapos : ∀ i, i ≤ m + 2 → 1 ≤ a i)
    (hh : SatisfiesFanSweep (m + 4) n tropicalCombine h)
    (hpaths : ∀ ε, 0 < ε →
      partitionFunction (@edge (m + 2) n) (splitBlack (natTarget m a)) (splitWhite (natTarget m a))
        (fun b w => Real.exp (rawEdgeScore
          (natPanels m (fun t i j => h (fanPanelPoint n t i j))) b w / ε)) =
      Real.exp (referenceScore (n := n)
        (natPanels m (fun t i j => h (fanPanelPoint n t i j))) / ε) *
        targetPathDeterminant (m + 2) n a (exponentialPanels n h ε)) :
    ∃ M : RetainedMatchings (n := n) (natTarget m a),
      (∀ N : RetainedMatchings (n := n) (natTarget m a),
        matchingScore (symmetricEdgeScore (natPanels m (fun t i j => h (fanPanelPoint n t i j)))) N ≤
        matchingScore (symmetricEdgeScore (natPanels m (fun t i j => h (fanPanelPoint n t i j)))) M) ∧
      h (targetPoint (m + 2) a) =
        capScore m n a (fun t i j => h (fanPanelPoint n t i j)) +
          matchingScore (symmetricEdgeScore (natPanels m (fun t i j => h (fanPanelPoint n t i j)))) M := by
  have hvalid := targetPoint_valid (m + 2) n a hsum
  apply matching_limit_completion m n a
    (fun t i j => h (fanPanelPoint n t i j)) (fun t j => h (fanSpokePoint n t j))
    (target_coordinate_bounds (m + 2) n a (by omega) hsum hapos) _ _ _
    (fun ε => exponentialFlag (m + 2) n h ε (targetPoint (m + 2) a))
    (fun ε => targetPathDeterminant (m + 2) n a (exponentialPanels n h ε))
    (h (targetPoint (m + 2) a)) _ _ hpaths _
  · intro t ht
    exact target_pair_bound (m + 2) n a hsum t (t + 1) (by omega) (by omega) (by omega)
  · intro t ht j
    dsimp only
    rw [fanPanelPoint_left]
  · intro t ht j
    dsimp only
    rw [fanPanelPoint_right]
  · intro ε hε
    exact exponentialFlag_positive (by omega) h ε hvalid
  · intro ε hε
    exact exponentialFlag_target_formula m n a h ε hsum
  · exact exponentialFlag_tropicalization (by omega) h hh hvalid

end FanIdentity.Full
