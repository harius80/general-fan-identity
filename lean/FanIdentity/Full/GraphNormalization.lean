import FanIdentity.Full.GraphSumBridge
import FanIdentity.Full.GlobalNormalization

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators
open PanelIncidence
attribute [local instance] Classical.propDecidable

def natTarget (m : Nat) (a : Nat → Nat) : Fin (m+3) → Nat := fun t ↦ a t.val
def natPanels (m : Nat) (H : Nat → Nat → Nat → ℝ) : PanelHeights (m+2) := fun t ↦ H t.val

theorem upperRetained_nat (m : Nat) (a : Nat → Nat) (t : Fin (m+2)) :
    upperRetained (natTarget m a) t = retainedUpper m a t.val := by
  funext u v
  apply propext
  have ht := t.isLt
  by_cases h0 : t.val = 0
  · simp [upperRetained, natTarget, leftAlpha, rightAlpha, Fin.val_castSucc,
      Fin.val_succ, retainedUpper, cappedUpper, redRectangle, h0]
    omega
  · by_cases hl : t.val = m+1
    · simp [upperRetained, natTarget, leftAlpha, rightAlpha, Fin.val_castSucc,
        Fin.val_succ, retainedUpper, cappedUpper, redRectangle, hl, Nat.add_assoc]
      omega
    · simp [upperRetained, natTarget, leftAlpha, rightAlpha, Fin.val_castSucc,
        Fin.val_succ, retainedUpper, cappedUpper, redRectangle, h0, hl,
        show 0 < t.val by omega, show t.val+1 < m+2 by omega]
      omega

theorem lowerRetained_nat (m : Nat) (a : Nat → Nat) (t : Fin (m+2)) :
    lowerRetained (natTarget m a) t = retainedLower m a t.val := by
  funext u v
  apply propext
  have ht := t.isLt
  by_cases h0 : t.val = 0
  · simp [lowerRetained, natTarget, leftAlpha, rightAlpha, Fin.val_castSucc,
      Fin.val_succ, retainedLower, cappedLower, h0]
    omega
  · by_cases hl : t.val = m+1
    · simp [lowerRetained, natTarget, leftAlpha, rightAlpha, Fin.val_castSucc,
        Fin.val_succ, retainedLower, cappedLower, hl, Nat.add_assoc]
      omega
    · simp [lowerRetained, natTarget, leftAlpha, rightAlpha, Fin.val_castSucc,
        Fin.val_succ, retainedLower, cappedLower, h0, hl,
        show 0 < t.val by omega, show t.val+1 < m+2 by omega]
      omega

theorem connector_shift_sum (n r : Nat) (Q : Nat → ℝ) :
    (∑ j ∈ Finset.range n, if r ≤ j then Q (j+1) else 0) = edgeSeam n r Q := by
  unfold edgeSeam
  rw [Finset.sum_range_succ']
  simp [Nat.lt_add_one_iff]

theorem retainedPotentialTotal_nat (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ)
    (hR : ∀ t, t < m+2 → ∀ j, H t j j = Q (t+1) j) :
    retainedPotentialTotal (n := n) (natTarget m a) (natPanels m H) =
      (∑ t ∈ Finset.range (m+2), triangleWeight n (retainedUpper m a t) (retainedLower m a t) (H t)) -
      (∑ t ∈ Finset.range (m+1), edgeSeam n (a (t+1)) (Q (t+1))) := by
  rw [retainedPotentialTotal_eq_panel_sum]
  congr 1
  · simp only [upperRetained_nat, lowerRetained_nat, natPanels]
    exact Fin.sum_univ_eq_sum_range
      (fun t ↦ triangleWeight n (retainedUpper m a t) (retainedLower m a t) (H t)) (m+2)
  · have hstep (t : Fin (m+2)) :
        (∑ j ∈ Finset.range n, if connectorRetained (natTarget m a) t j then
          natPanels m H t (j+1) (j+1) else 0) =
        if t.val < m+1 then edgeSeam n (a (t.val+1)) (Q (t.val+1)) else 0 := by
      by_cases ht : t.val < m+1
      · rw [if_pos ht]
        simp only [connectorRetained, natTarget, rightAlpha, Fin.val_succ, natPanels,
          show t.val+1 < m+2 by omega, true_and, hR t.val t.isLt]
        exact connector_shift_sum n (a (t.val+1)) (Q (t.val+1))
      · rw [if_neg ht]
        simp [connectorRetained, show ¬t.val+1 < m+2 by omega]
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range
      (fun t ↦ if t < m+1 then edgeSeam n (a (t+1)) (Q (t+1)) else 0) (m+2)]
    rw [Finset.sum_range_succ]
    simp only [Nat.lt_irrefl, if_false, add_zero]
    apply Finset.sum_congr rfl
    intro t ht
    rw [if_pos (Finset.mem_range.mp ht)]

theorem forcedScore_nat (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ)
    (hsum : ∀ t : Fin (m+2), leftAlpha (natTarget m a) t + rightAlpha (natTarget m a) t ≤ n) :
    forcedScore (by omega : 2 ≤ m+2) hsum (rawEdgeScore (natPanels m H)) =
      ∑ t ∈ Finset.range (m+2), forcedPanelWeight m n a H t := by
  rw [forcedScore_eq_panel_sum]
  have hlast (t : Nat) : (t+1=m+2) ↔ t=m+1 := by omega
  simp only [firstAlpha, lastAlpha, leftAlpha, rightAlpha, natTarget, natPanels,
    Fin.val_zero, Fin.val_last, Fin.val_castSucc, Fin.val_succ, hlast]
  exact Fin.sum_univ_eq_sum_range (forcedPanelWeight m n a H) (m+2)

theorem referenceScore_nat (m n : Nat) (H : Nat → Nat → Nat → ℝ) :
    referenceScore (n := n) (natPanels m H) =
      ∑ t ∈ Finset.range (m+2), referenceWeight n (H t) := by
  rw [referenceScore_eq_panel_sum]
  exact Fin.sum_univ_eq_sum_range (fun t ↦ referenceWeight n (H t)) (m+2)

/-- Normalization on the actual graph, including its forced-edge and
reference scores. No coefficient or geometric equality is assumed. -/
theorem actual_graph_normalization (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ)
    (ha : ∀ t, t ≤ m+2 → 1 ≤ a t ∧ a t < n)
    (hab : ∀ t, t < m+2 → a t + a (t+1) ≤ n)
    (hsum : ∀ t : Fin (m+2), leftAlpha (natTarget m a) t + rightAlpha (natTarget m a) t ≤ n)
    (hL : ∀ t, t < m+2 → ∀ j, H t 0 j = Q t j)
    (hR : ∀ t, t < m+2 → ∀ j, H t j j = Q (t+1) j) :
    (H 0 (n-a 0) n + H (m+1) (a (m+2)) n) / 2 +
      retainedPotentialTotal (n := n) (natTarget m a) (natPanels m H) +
      referenceScore (n := n) (natPanels m H) -
      forcedScore (by omega : 2 ≤ m+2) hsum (rawEdgeScore (natPanels m H)) =
      Q 0 n + (∑ t ∈ Finset.range (m+2), edgePrefix n (a (t+1)) (Q (t+1))) -
      (edgePrefix n n (Q 0) - edgePrefix n (a 0) (Q 0)) := by
  rw [retainedPotentialTotal_nat m n a H Q hR, referenceScore_nat, forcedScore_nat]
  have h := global_normalization m n a H Q ha hab hL hR
  simp only [normalizedPanelWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  linarith

end FanIdentity.Full
