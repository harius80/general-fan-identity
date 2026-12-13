import FanIdentity.Full.IntegerFlags
import FanIdentity.Full.GraphNormalization
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators

/-- The point on the face opposite the fan apex, with the specified
non-apex coordinates. There are k panels and k+2 simplex coordinates. -/
def targetPoint (k : Nat) (a : Nat → Nat) : IntegerPoint :=
  fun i ↦ if 1 ≤ i ∧ i < k+2 then (a (i-1) : Int) else 0

@[simp] theorem targetPoint_zero (k : Nat) (a : Nat → Nat) : targetPoint k a 0 = 0 := by
  simp [targetPoint]

theorem targetPoint_succ (k : Nat) (a : Nat → Nat) (i : Nat) (hi : i ≤ k) :
    targetPoint k a (i+1) = (a i : Int) := by
  simp [targetPoint, show i+1 < k+2 by omega]

theorem targetPoint_valid (k n : Nat) (a : Nat → Nat)
    (hsum : (∑ i ∈ Finset.range (k+1), a i) = n) :
    OnSimplex (k+2) n (targetPoint k a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp only [targetPoint]; split_ifs <;> omega
  · intro i hi
    simp [targetPoint, show ¬i < k+2 by omega]
  · rw [Finset.sum_range_succ']
    simp only [targetPoint_zero, add_zero]
    calc
      _ = ∑ i ∈ Finset.range (k+1), (a i : Int) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact targetPoint_succ k a i (by have := Finset.mem_range.mp hi; omega)
      _ = n := by exact_mod_cast hsum

theorem pointCounts_targetPoint (k : Nat) (a : Nat → Nat) :
    pointCounts (k+2) (targetPoint k a) =
      (fun t ↦ if t.val=0 then 0 else a (t.val-1)) := by
  funext t
  by_cases ht : t.val=0
  · simp [pointCounts, targetPoint, ht]
  · simp [pointCounts, targetPoint, ht, show 1 ≤ t.val by omega, t.isLt]

theorem target_pair_bound (k n : Nat) (a : Nat → Nat)
    (hsum : (∑ i ∈ Finset.range (k+1), a i) = n)
    (i j : Nat) (hi : i ≤ k) (hj : j ≤ k) (hij : i ≠ j) : a i + a j ≤ n := by
  have hsub : ({i,j} : Finset Nat) ⊆ Finset.range (k+1) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> apply Finset.mem_range.mpr <;> omega
  have h := Finset.sum_le_sum_of_subset (f := a) hsub
  simpa [Finset.sum_pair hij, hsum] using h

theorem target_coordinate_bounds (k n : Nat) (a : Nat → Nat) (hk : 1 ≤ k)
    (hsum : (∑ i ∈ Finset.range (k+1), a i) = n)
    (hpos : ∀ i, i ≤ k → 1 ≤ a i) :
    ∀ i, i ≤ k → 1 ≤ a i ∧ a i < n := by
  intro i hi
  refine ⟨hpos i hi, ?_⟩
  by_cases hzero : i=0
  · subst i
    have h := target_pair_bound k n a hsum 0 1 (by omega) hk (by omega)
    have := hpos 1 hk
    omega
  · have h := target_pair_bound k n a hsum i 0 hi (by omega) hzero
    have := hpos 0 (by omega)
    omega

theorem natTarget_pair_bounds (m n : Nat) (a : Nat → Nat)
    (hsum : (∑ i ∈ Finset.range (m+3), a i) = n) :
    ∀ t : Fin (m+2), leftAlpha (natTarget m a) t + rightAlpha (natTarget m a) t ≤ n := by
  intro t
  change a t.val + a (t.val+1) ≤ n
  exact target_pair_bound (m+2) n a hsum t.val (t.val+1)
    (by have := t.isLt; omega) (by have := t.isLt; omega) (by omega)

end FanIdentity.Full
