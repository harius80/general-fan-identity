import FanIdentity.Full.PanelWeights
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full.PanelIncidence
open scoped BigOperators
open FanIdentity.PanelCancellation

/-- Extend heights by zero outside the triangular panel. -/
def triangularHeight (H : Nat → Nat → ℝ) (i j : Nat) : ℝ := if i ≤ j then H i j else 0

theorem endpointWeight_triangular (n di dj : Nat) (P : Nat → Nat → Prop)
    [DecidableRel P] (H : Nat → Nat → ℝ)
    (hvalid : ∀ u v, P u v → u+di ≤ v+dj) :
    endpointWeight n di dj P (triangularHeight H) = endpointWeight n di dj P H := by
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hp : P u v
  · simp [hp, triangularHeight, hvalid u v hp]
  · simp [hp]

theorem coefficientWeight_congr_triangular (n : Nat) (c d : Nat → Nat → Int)
    (H : Nat → Nat → ℝ)
    (heq : ∀ i j, i ≤ j → j ≤ n → c i j = d i j) :
    coefficientWeight n c (triangularHeight H) = coefficientWeight n d (triangularHeight H) := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i ≤ j
  · rw [heq i j hij (by have := Finset.mem_range.mp hj; omega)]
  · simp [triangularHeight, hij]

/-- Left-panel normalization for actual sums of geometric endpoint weights. -/
theorem left_panel_weight (n a : Nat) (H : Nat → Nat → ℝ)
    (ha : 1 ≤ a) (han : a < n) :
    triangleWeight n (fun u v ↦ u ≤ v ∧ v-u < a) (fun u v ↦ u < v ∧ v-u ≤ a) H +
      referenceWeight n H - leftForcedWeight n a H =
      coefficientWeight n (fun i j ↦ leftBoundaryTwice n i j a) (triangularHeight H) / 2 := by
  have h := coefficientWeight_congr_triangular n
    (fun i j ↦ triangleIncidence n i j (fun u v ↦ u ≤ v ∧ v-u < a)
      (fun u v ↦ u < v ∧ v-u ≤ a) - 2*referenceIncidence n i j + 2*leftForcedIncidence n i j a)
    (fun i j ↦ leftBoundaryTwice n i j a) H
    (fun i j hij hjn ↦ left_geometric_cancellation n i j a hij hjn ha han)
  rw [coefficientWeight_add, coefficientWeight_sub,
    coefficientWeight_mul, coefficientWeight_mul] at h
  rw [← triangleWeight_eq_coefficient, ← neg_eq_iff_eq_neg.mpr (referenceWeight_eq_coefficient n _),
    ← neg_eq_iff_eq_neg.mpr (leftForcedWeight_eq_coefficient n a _)] at h
  have ht : triangleWeight n (fun u v ↦ u ≤ v ∧ v-u < a)
      (fun u v ↦ u < v ∧ v-u ≤ a) (triangularHeight H) =
      triangleWeight n (fun u v ↦ u ≤ v ∧ v-u < a)
      (fun u v ↦ u < v ∧ v-u ≤ a) H := by
    dsimp [triangleWeight]
    rw [endpointWeight_triangular n 0 1 _ H (by intros; omega),
      endpointWeight_triangular n 1 1 _ H (by intros; omega),
      endpointWeight_triangular n 0 0 _ H (by intros; omega),
      endpointWeight_triangular n 1 0 _ H (by intros; omega)]
  have hr : referenceWeight n (triangularHeight H) = referenceWeight n H := by
    dsimp [referenceWeight]
    rw [endpointWeight_triangular n 0 0 _ H (by intros; omega),
      endpointWeight_triangular n 1 1 _ H (by intros; omega)]
  have hf : leftForcedWeight n a (triangularHeight H) = leftForcedWeight n a H := by
    dsimp [leftForcedWeight]
    rw [endpointWeight_triangular n 1 0 _ H (by intros; omega),
      endpointWeight_triangular n 1 1 _ H (by intros; omega)]
  rw [ht, hr, hf] at h
  norm_num only at h
  linarith

theorem triangleWeight_triangular (n : Nat) (U D : Nat → Nat → Prop)
    [DecidableRel U] [DecidableRel D] (H : Nat → Nat → ℝ)
    (hU : ∀ u v, U u v → u ≤ v) (hD : ∀ u v, D u v → u < v) :
    triangleWeight n U D (triangularHeight H) = triangleWeight n U D H := by
  dsimp [triangleWeight]
  rw [endpointWeight_triangular n 0 1 U H (by intro u v hp; have := hU u v hp; omega),
    endpointWeight_triangular n 1 1 U H (by intro u v hp; have := hU u v hp; omega),
    endpointWeight_triangular n 0 0 D H (by intro u v hp; have := hD u v hp; omega),
    endpointWeight_triangular n 1 0 D H (by intro u v hp; have := hD u v hp; omega)]

theorem referenceWeight_triangular (n : Nat) (H : Nat → Nat → ℝ) :
    referenceWeight n (triangularHeight H) = referenceWeight n H := by
  dsimp [referenceWeight]
  rw [endpointWeight_triangular n 0 0 _ H (by intros; omega),
    endpointWeight_triangular n 1 1 _ H (by intros; omega)]

theorem middle_panel_weight (n : Nat) (H : Nat → Nat → ℝ) (hn : 1 ≤ n) :
    triangleWeight n (fun u v ↦ u ≤ v) (fun u v ↦ u < v) H + referenceWeight n H =
      coefficientWeight n (middleBoundaryTwice n) (triangularHeight H) / 2 := by
  have h := coefficientWeight_congr_triangular n
    (fun i j ↦ triangleIncidence n i j (fun u v ↦ u ≤ v) (fun u v ↦ u < v) -
      2*referenceIncidence n i j) (middleBoundaryTwice n) H
    (fun i j hij hjn ↦ middle_geometric_cancellation n i j hn hij hjn)
  rw [coefficientWeight_sub, coefficientWeight_mul] at h
  rw [← triangleWeight_eq_coefficient, ← neg_eq_iff_eq_neg.mpr (referenceWeight_eq_coefficient n _),
    triangleWeight_triangular n _ _ H (by intros; assumption) (by intros; assumption),
    referenceWeight_triangular] at h
  norm_num only at h
  linarith

theorem right_panel_weight (n r : Nat) (H : Nat → Nat → ℝ)
    (hr : 1 ≤ r) (hrn : r < n) :
    triangleWeight n (fun u v ↦ u ≤ v ∧ u < r) (fun u v ↦ u < v ∧ u < r) H +
      referenceWeight n H - rightForcedWeight n r H =
      coefficientWeight n (fun i j ↦ rightBoundaryTwice n i j r) (triangularHeight H) / 2 := by
  have h := coefficientWeight_congr_triangular n
    (fun i j ↦ triangleIncidence n i j (fun u v ↦ u ≤ v ∧ u < r)
      (fun u v ↦ u < v ∧ u < r) - 2*referenceIncidence n i j + 2*rightForcedIncidence n i j r)
    (fun i j ↦ rightBoundaryTwice n i j r) H
    (fun i j hij hjn ↦ right_geometric_cancellation n i j r hij hjn hr hrn)
  rw [coefficientWeight_add, coefficientWeight_sub,
    coefficientWeight_mul, coefficientWeight_mul] at h
  rw [← triangleWeight_eq_coefficient, ← neg_eq_iff_eq_neg.mpr (referenceWeight_eq_coefficient n _),
    ← neg_eq_iff_eq_neg.mpr (rightForcedWeight_eq_coefficient n r _),
    triangleWeight_triangular n _ _ H (by intros; omega) (by intros; omega),
    referenceWeight_triangular] at h
  have hf : rightForcedWeight n r (triangularHeight H) = rightForcedWeight n r H := by
    dsimp [rightForcedWeight]
    rw [endpointWeight_triangular n 0 0 _ H (by intros; omega),
      endpointWeight_triangular n 1 1 _ H (by intros; omega)]
  rw [hf] at h
  norm_num only at h
  linarith

theorem coefficientWeight_point (n u v : Nat) (H : Nat → Nat → ℝ)
    (hu : u ≤ n) (hv : v ≤ n) :
    coefficientWeight n (fun i j ↦ ind (i=u ∧ j=v)) H = H u v := by
  simp [coefficientWeight, ind, ite_and, Finset.sum_ite_irrel, show u < n+1 by omega, show v < n+1 by omega]

theorem coefficientWeight_diagonal (n : Nat) (P : Nat → Prop) [DecidablePred P]
    (H : Nat → Nat → ℝ) :
    coefficientWeight n (fun i j ↦ ind (i=j ∧ P j)) H =
      ∑ j ∈ Finset.range (n+1), if P j then H j j else 0 := by
  unfold coefficientWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : P j <;> simp [ind, hp, hj]

theorem coefficientWeight_left (n : Nat) (P : Nat → Prop) [DecidablePred P]
    (H : Nat → Nat → ℝ) :
    coefficientWeight n (fun i j ↦ ind (i=0 ∧ P j)) H =
      ∑ j ∈ Finset.range (n+1), if P j then H 0 j else 0 := by
  simp [coefficientWeight, ind, ite_and, Finset.sum_ite_irrel]

theorem left_boundary_evaluation (n a : Nat) (H : Nat → Nat → ℝ) (ha : a ≤ n) :
    coefficientWeight n (fun i j ↦ leftBoundaryTwice n i j a) (triangularHeight H) =
      H n n - H (n-a) n +
      2 * (∑ j ∈ Finset.range (n+1), if 1 ≤ j ∧ j < n then H j j else 0) -
      2 * (∑ j ∈ Finset.range (n+1), if a < j ∧ j < n then H 0 j else 0) := by
  have hcap : (fun i j ↦ ind (i+a=n ∧ j=n)) =
      (fun i j ↦ ind (i=n-a ∧ j=n)) := by
    funext i j
    congr 1
    apply propext
    omega
  unfold leftBoundaryTwice
  rw [coefficientWeight_sub, coefficientWeight_add, coefficientWeight_sub,
    coefficientWeight_mul, coefficientWeight_mul, hcap,
    coefficientWeight_point n n n _ (by omega) (by omega),
    coefficientWeight_point n (n-a) n _ (by omega) (by omega),
    coefficientWeight_diagonal, coefficientWeight_left]
  simp [triangularHeight, Nat.sub_le]

theorem middle_boundary_evaluation (n : Nat) (H : Nat → Nat → ℝ) :
    coefficientWeight n (middleBoundaryTwice n) (triangularHeight H) =
      H 0 n + H n n +
      2 * (∑ j ∈ Finset.range (n+1), if 1 ≤ j ∧ j < n then H j j else 0) := by
  unfold middleBoundaryTwice
  rw [coefficientWeight_add, coefficientWeight_add, coefficientWeight_mul,
    coefficientWeight_point n 0 n _ (by omega) (by omega),
    coefficientWeight_point n n n _ (by omega) (by omega), coefficientWeight_diagonal]
  simp [triangularHeight]

theorem right_boundary_evaluation (n r : Nat) (H : Nat → Nat → ℝ) (hr : r ≤ n) :
    coefficientWeight n (fun i j ↦ rightBoundaryTwice n i j r) (triangularHeight H) =
      H 0 n - H r n +
      2 * (∑ j ∈ Finset.range (n+1), if 1 ≤ j ∧ j ≤ r then H j j else 0) := by
  unfold rightBoundaryTwice
  rw [coefficientWeight_add, coefficientWeight_sub, coefficientWeight_mul,
    coefficientWeight_point n 0 n _ (by omega) (by omega),
    coefficientWeight_point n r n _ hr (by omega), coefficientWeight_diagonal]
  simp [triangularHeight, hr]

end FanIdentity.Full.PanelIncidence
