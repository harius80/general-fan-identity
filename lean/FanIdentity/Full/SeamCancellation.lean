import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators

/-- The exact telescoping of all panel boundary terms. Here `m+2` is the
number of panels, `A t` is the top endpoint of seam t, `B t` its prefix
through level n-1, and `C t` its prefix through the target coordinate.
The cap and seam terms are included on the left. -/
theorem fan_boundary_telescoping (m : Nat) (A B C : Nat → ℝ) (capL capR : ℝ) :
    (capL + capR) / 2 +
      (A 1 / 2 - capL / 2 + B 1 - B 0 + C 0) +
      (∑ t ∈ Finset.range m, ((A (t+1) + A (t+2)) / 2 + B (t+2))) +
      (A (m+1) / 2 - capR / 2 + C (m+2)) -
      (∑ t ∈ Finset.range (m+1), (B (t+1) + A (t+1) - C (t+1))) =
      A 0 + (∑ t ∈ Finset.range (m+2), C (t+1)) - (B 0 + A 0 - C 0) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ m ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    simp only [Nat.add_assoc] at ih ⊢
    linarith

end FanIdentity.Full
