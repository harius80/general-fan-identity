import FanIdentity.Full.PanelIncidence
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full.PanelIncidence
open scoped BigOperators
open FanIdentity.PanelCancellation

/-- Rearrange two finite two-dimensional sums without any convergence issue. -/
theorem sum_grid_comm {A B C D R : Type*} [AddCommMonoid R]
    (s : Finset A) (t : Finset B) (u : Finset C) (v : Finset D)
    (f : A → B → C → D → R) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc
    _ = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, f a b c d := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, f a b c d := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      exact Finset.sum_comm

/-- Incidence counts really are the coefficients of the sum of endpoint
heights over the geometric cell set. -/
theorem incidence_weight (n di dj : Nat) (P : Nat → Nat → Prop) [DecidableRel P]
    (H : Nat → Nat → ℝ) (hdi : di ≤ 1) (hdj : dj ≤ 1) :
    (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
      (incidence n di dj i j P : ℝ) * H i j) =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if P a b then H (a+di) (b+dj) else 0 := by
  classical
  simp only [incidence, Int.cast_sum, Finset.sum_mul]
  simp_rw [apply_ite (Int.cast : Int → ℝ), Int.cast_zero, ite_mul, zero_mul]
  rw [sum_grid_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha' : a + di < n+1 := by have := Finset.mem_range.mp ha; omega
  have hb' : b + dj < n+1 := by have := Finset.mem_range.mp hb; omega
  simp only [ind]
  split_ifs with hP
  · simp [Finset.sum_ite_irrel, ha', hb', eq_comm]
  · simp

def coefficientWeight (n : Nat) (c : Nat → Nat → Int) (H : Nat → Nat → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), (c i j : ℝ) * H i j

def endpointWeight (n di dj : Nat) (P : Nat → Nat → Prop) [DecidableRel P]
    (H : Nat → Nat → ℝ) : ℝ :=
  ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
    if P a b then H (a+di) (b+dj) else 0

/-- Sum of the two red-side endpoint potentials of every chosen triangle. -/
def triangleWeight (n : Nat) (U D : Nat → Nat → Prop) [DecidableRel U]
    [DecidableRel D] (H : Nat → Nat → ℝ) : ℝ :=
  (endpointWeight n 0 1 U H + endpointWeight n 1 1 U H +
    endpointWeight n 0 0 D H + endpointWeight n 1 0 D H) / 2

/-- The logarithmic weight of the actual reference matching in one panel. -/
def referenceWeight (n : Nat) (H : Nat → Nat → ℝ) : ℝ :=
  -(endpointWeight n 0 0 (fun a b ↦ a < b) H +
    endpointWeight n 1 1 (fun a b ↦ a < b) H)

def leftForcedWeight (n a : Nat) (H : Nat → Nat → ℝ) : ℝ :=
  -(endpointWeight n 1 0 (fun u v ↦ u < v ∧ a < v-u) H +
    endpointWeight n 1 1 (fun u v ↦ u < v ∧ a < v-u) H)

def rightForcedWeight (n r : Nat) (H : Nat → Nat → ℝ) : ℝ :=
  -(endpointWeight n 0 0 (fun u v ↦ u < v ∧ r ≤ u) H +
    endpointWeight n 1 1 (fun u v ↦ u < v ∧ r ≤ u) H)

theorem coefficientWeight_add (n : Nat) (c d : Nat → Nat → Int) (H : Nat → Nat → ℝ) :
    coefficientWeight n (fun i j ↦ c i j + d i j) H =
      coefficientWeight n c H + coefficientWeight n d H := by
  simp [coefficientWeight, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem coefficientWeight_sub (n : Nat) (c d : Nat → Nat → Int) (H : Nat → Nat → ℝ) :
    coefficientWeight n (fun i j ↦ c i j - d i j) H =
      coefficientWeight n c H - coefficientWeight n d H := by
  simp [coefficientWeight, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem coefficientWeight_mul (n : Nat) (a : Int) (c : Nat → Nat → Int)
    (H : Nat → Nat → ℝ) :
    coefficientWeight n (fun i j ↦ a * c i j) H = (a : ℝ) * coefficientWeight n c H := by
  simp [coefficientWeight, Int.cast_mul, mul_assoc, Finset.mul_sum]

theorem triangleWeight_eq_coefficient (n : Nat) (U D : Nat → Nat → Prop)
    [DecidableRel U] [DecidableRel D] (H : Nat → Nat → ℝ) :
    2 * triangleWeight n U D H = coefficientWeight n (fun i j ↦ triangleIncidence n i j U D) H := by
  simp only [triangleIncidence, coefficientWeight, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [incidence_weight n 0 1 U H (by omega) (by omega),
    incidence_weight n 1 1 U H (by omega) (by omega),
    incidence_weight n 0 0 D H (by omega) (by omega),
    incidence_weight n 1 0 D H (by omega) (by omega)]
  dsimp [triangleWeight, endpointWeight]
  ring

theorem referenceWeight_eq_coefficient (n : Nat) (H : Nat → Nat → ℝ) :
    referenceWeight n H = -coefficientWeight n (referenceIncidence n) H := by
  simp only [referenceIncidence, coefficientWeight, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [incidence_weight n 0 0 _ H (by omega) (by omega),
    incidence_weight n 1 1 _ H (by omega) (by omega)]
  rfl

theorem leftForcedWeight_eq_coefficient (n a : Nat) (H : Nat → Nat → ℝ) :
    leftForcedWeight n a H = -coefficientWeight n (fun i j ↦ leftForcedIncidence n i j a) H := by
  simp only [leftForcedIncidence, coefficientWeight, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [incidence_weight n 1 0 _ H (by omega) (by omega),
    incidence_weight n 1 1 _ H (by omega) (by omega)]
  rfl

theorem rightForcedWeight_eq_coefficient (n r : Nat) (H : Nat → Nat → ℝ) :
    rightForcedWeight n r H = -coefficientWeight n (fun i j ↦ rightForcedIncidence n i j r) H := by
  simp only [rightForcedIncidence, coefficientWeight, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [incidence_weight n 0 0 _ H (by omega) (by omega),
    incidence_weight n 1 1 _ H (by omega) (by omega)]
  rfl

end FanIdentity.Full.PanelIncidence
