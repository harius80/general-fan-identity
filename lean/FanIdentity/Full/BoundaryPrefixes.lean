import FanIdentity.Full.PanelBoundary

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators

def edgePrefix (n r : Nat) (Q : Nat → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), if 1 ≤ j ∧ j ≤ r then Q j else 0

def edgeBelow (n : Nat) (Q : Nat → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), if 1 ≤ j ∧ j < n then Q j else 0

def edgeTail (n r : Nat) (Q : Nat → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), if r < j ∧ j < n then Q j else 0

def edgeSeam (n r : Nat) (Q : Nat → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), if r < j then Q j else 0

theorem edgeTail_eq (n r : Nat) (Q : Nat → ℝ) (hr : r < n) :
    edgeTail n r Q = edgeBelow n Q - edgePrefix n r Q := by
  unfold edgeTail edgeBelow edgePrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> first | omega | ring

theorem edgePrefix_full (n : Nat) (Q : Nat → ℝ) (hn : 1 ≤ n) :
    edgePrefix n n Q = edgeBelow n Q + Q n := by
  unfold edgePrefix edgeBelow
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [le_refl, and_true, Nat.lt_irrefl, and_false, if_false, add_zero, if_pos hn]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  simp [hjn, Nat.le_of_lt hjn]

theorem edgeSeam_eq (n r : Nat) (Q : Nat → ℝ) (hr : r < n) :
    edgeSeam n r Q = edgeBelow n Q + Q n - edgePrefix n r Q := by
  rw [← edgePrefix_full n Q (by omega)]
  unfold edgeSeam edgePrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  split_ifs <;> first | omega | ring

end FanIdentity.Full
