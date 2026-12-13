import FanIdentity.PanelCancellation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

/-! Counts of actual triangle-side and reference-edge incidences. -/
namespace FanIdentity.Full.PanelIncidence
open scoped BigOperators
open FanIdentity.PanelCancellation

variable {R : Type*} [AddCommMonoid R]

theorem sum_shift_indicator (n d v : Nat) (f : Nat → R) :
    (∑ i ∈ Finset.range n, if i + d = v then f i else 0) =
      if d ≤ v ∧ v - d < n then f (v - d) else 0 := by
  classical
  by_cases hv : d ≤ v ∧ v - d < n
  · rw [if_pos hv]
    rw [Finset.sum_eq_single (v - d)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      rw [if_neg (by omega)]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hv.2))
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.mp hi; omega)]

/-- Number of chosen cells whose endpoint shifted by `(di,dj)` is `(i,j)`. -/
def incidence (n di dj i j : Nat) (P : Nat → Nat → Prop) [DecidableRel P] : Int :=
  ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
    if a + di = i then (if b + dj = j then ind (P a b) else 0) else 0

theorem incidence_eq (n di dj i j : Nat) (P : Nat → Nat → Prop) [DecidableRel P] :
    incidence n di dj i j P =
      ind (di ≤ i ∧ i - di < n ∧ dj ≤ j ∧ j - dj < n ∧ P (i-di) (j-dj)) := by
  unfold incidence
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_shift_indicator]
  split_ifs with hi
  · rw [sum_shift_indicator]
    split_ifs with hj
    · simp [ind, hi.1, hi.2, hj.1, hj.2]
    · simp only [ind]
      split_ifs <;> omega
  · simp only [ind]
    split_ifs <;> omega

/-- Triangle red sides: an upper cell uses its two top vertices, and a
lower cell uses its two bottom vertices. This is twice the logarithm of G. -/
def triangleIncidence (n i j : Nat) (U D : Nat → Nat → Prop)
    [DecidableRel U] [DecidableRel D] : Int :=
  incidence n 0 1 i j U + incidence n 1 1 i j U +
  incidence n 0 0 i j D + incidence n 1 0 i j D

def referenceIncidence (n i j : Nat) : Int :=
  incidence n 0 0 i j (fun a b ↦ a < b) +
  incidence n 1 1 i j (fun a b ↦ a < b)

def leftForcedIncidence (n i j a : Nat) : Int :=
  incidence n 1 0 i j (fun u v ↦ u < v ∧ a < v-u) +
  incidence n 1 1 i j (fun u v ↦ u < v ∧ a < v-u)

def rightForcedIncidence (n i j r : Nat) : Int :=
  incidence n 0 0 i j (fun u v ↦ u < v ∧ r ≤ u) +
  incidence n 1 1 i j (fun u v ↦ u < v ∧ r ≤ u)

set_option maxHeartbeats 4000000 in
theorem referenceIncidence_eq (n i j : Nat) (hij : i ≤ j) (hjn : j ≤ n) :
    referenceIncidence n i j = referenceExponent n i j := by
  simp only [referenceIncidence, incidence_eq, referenceExponent, ind]
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
theorem leftForcedIncidence_eq (n i j a : Nat) (hij : i ≤ j) (hjn : j ≤ n)
    (ha : 1 ≤ a) : leftForcedIncidence n i j a = leftForcedExponent n i j a := by
  simp only [leftForcedIncidence, incidence_eq, leftForcedExponent, ind]
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
theorem rightForcedIncidence_eq (n i j r : Nat) (hij : i ≤ j) (hjn : j ≤ n) :
    rightForcedIncidence n i j r = rightForcedExponent n i j r := by
  simp only [rightForcedIncidence, incidence_eq, rightForcedExponent, ind]
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
theorem leftTriangleIncidence_eq (n i j a : Nat) (hij : i ≤ j) (hjn : j ≤ n)
    (ha : 1 ≤ a) :
    triangleIncidence n i j (fun u v ↦ u ≤ v ∧ v-u < a)
      (fun u v ↦ u < v ∧ v-u ≤ a) = leftTriangleTwice n i j a := by
  simp only [triangleIncidence, incidence_eq, leftTriangleTwice, ind]
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
theorem middleTriangleIncidence_eq (n i j : Nat) (hij : i ≤ j) (hjn : j ≤ n) :
    triangleIncidence n i j (fun u v ↦ u ≤ v) (fun u v ↦ u < v) =
      middleTriangleTwice n i j := by
  simp only [triangleIncidence, incidence_eq, middleTriangleTwice, ind]
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
theorem rightTriangleIncidence_eq (n i j r : Nat) (hij : i ≤ j) (hjn : j ≤ n) :
    triangleIncidence n i j (fun u v ↦ u ≤ v ∧ u < r)
      (fun u v ↦ u < v ∧ u < r) = rightTriangleTwice n i j r := by
  simp only [triangleIncidence, incidence_eq, rightTriangleTwice, ind]
  repeat' first | omega | split

/-- The three cancellation laws now refer to incidences of actual sides. -/
theorem left_geometric_cancellation (n i j a : Nat) (hij : i ≤ j) (hjn : j ≤ n)
    (ha : 1 ≤ a) (han : a < n) :
    triangleIncidence n i j (fun u v ↦ u ≤ v ∧ v-u < a)
      (fun u v ↦ u < v ∧ v-u ≤ a) - 2 * referenceIncidence n i j +
      2 * leftForcedIncidence n i j a = leftBoundaryTwice n i j a := by
  rw [leftTriangleIncidence_eq n i j a hij hjn ha,
    referenceIncidence_eq n i j hij hjn, leftForcedIncidence_eq n i j a hij hjn ha]
  exact left_panel_cancellation n i j a hij hjn ha han

theorem middle_geometric_cancellation (n i j : Nat) (hn : 1 ≤ n)
    (hij : i ≤ j) (hjn : j ≤ n) :
    triangleIncidence n i j (fun u v ↦ u ≤ v) (fun u v ↦ u < v) -
      2 * referenceIncidence n i j = middleBoundaryTwice n i j := by
  rw [middleTriangleIncidence_eq n i j hij hjn, referenceIncidence_eq n i j hij hjn]
  exact middle_panel_cancellation n i j hn hij hjn

theorem right_geometric_cancellation (n i j r : Nat) (hij : i ≤ j) (hjn : j ≤ n)
    (hr : 1 ≤ r) (hrn : r < n) :
    triangleIncidence n i j (fun u v ↦ u ≤ v ∧ u < r)
      (fun u v ↦ u < v ∧ u < r) - 2 * referenceIncidence n i j +
      2 * rightForcedIncidence n i j r = rightBoundaryTwice n i j r := by
  rw [rightTriangleIncidence_eq n i j r hij hjn,
    referenceIncidence_eq n i j hij hjn, rightForcedIncidence_eq n i j r hij hjn]
  exact right_panel_cancellation n i j r hij hjn hr hrn

def redRectangle (a b u v : Nat) : Prop := u ≤ v ∧ u < b ∧ v-u < a
instance (a b : Nat) : DecidableRel (redRectangle a b) := fun u v ↦
  inferInstanceAs (Decidable (u ≤ v ∧ u < b ∧ v-u < a))

def redForcedIncidence (n i j a b : Nat) : Int :=
  incidence n 0 1 i j (redRectangle a b) + incidence n 1 1 i j (redRectangle a b)

set_option maxHeartbeats 8000000 in
/-- The two triangles of each forced red pair contribute twice its two
shared endpoints. This proves the red-rectangle cancellation geometrically. -/
theorem red_rectangle_cancellation (n i j a b : Nat) (hab : a + b ≤ n)
    (hij : i ≤ j) (hjn : j ≤ n) :
    triangleIncidence n i j (redRectangle a b)
      (fun u v ↦ u < v ∧ u < b ∧ v-u ≤ a) = 2 * redForcedIncidence n i j a b := by
  simp only [triangleIncidence, redForcedIncidence, incidence_eq, redRectangle, ind]
  repeat' first | omega | split

end FanIdentity.Full.PanelIncidence
