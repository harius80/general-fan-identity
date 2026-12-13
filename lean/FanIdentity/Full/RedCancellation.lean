import FanIdentity.Full.PanelBoundary

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full.PanelIncidence
open scoped BigOperators

theorem endpointWeight_partition (n di dj : Nat) (P Q : Nat → Nat → Prop)
    [DecidableRel P] [DecidableRel Q] (H : Nat → Nat → ℝ)
    (hQ : ∀ u v, Q u v → P u v) :
    endpointWeight n di dj P H = endpointWeight n di dj (fun u v ↦ P u v ∧ ¬Q u v) H +
      endpointWeight n di dj Q H := by
  unfold endpointWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hq : Q u v
  · simp [hq, hQ u v hq]
  · simp [hq]

theorem triangleWeight_partition (n : Nat) (U D RU RD : Nat → Nat → Prop)
    [DecidableRel U] [DecidableRel D] [DecidableRel RU] [DecidableRel RD]
    (H : Nat → Nat → ℝ) (hU : ∀ u v, RU u v → U u v) (hD : ∀ u v, RD u v → D u v) :
    triangleWeight n U D H =
      triangleWeight n (fun u v ↦ U u v ∧ ¬RU u v) (fun u v ↦ D u v ∧ ¬RD u v) H +
      triangleWeight n RU RD H := by
  unfold triangleWeight
  rw [endpointWeight_partition n 0 1 U RU H hU,
    endpointWeight_partition n 1 1 U RU H hU,
    endpointWeight_partition n 0 0 D RD H hD,
    endpointWeight_partition n 1 0 D RD H hD]
  ring

/-- Logarithmic product of the actual red-rectangle matching edges. -/
def redForcedWeight (n a b : Nat) (H : Nat → Nat → ℝ) : ℝ :=
  -(endpointWeight n 0 1 (redRectangle a b) H + endpointWeight n 1 1 (redRectangle a b) H)

theorem redForcedWeight_eq_coefficient (n a b : Nat) (H : Nat → Nat → ℝ) :
    redForcedWeight n a b H =
      -coefficientWeight n (fun i j ↦ redForcedIncidence n i j a b) H := by
  simp only [redForcedIncidence, coefficientWeight, Int.cast_add, add_mul, Finset.sum_add_distrib]
  rw [incidence_weight n 0 1 _ H (by omega) (by omega),
    incidence_weight n 1 1 _ H (by omega) (by omega)]
  rfl

theorem red_triangle_weight (n a b : Nat) (H : Nat → Nat → ℝ) (hab : a+b ≤ n) :
    triangleWeight n (redRectangle a b) (fun u v ↦ u < v ∧ u < b ∧ v-u ≤ a) H =
      -redForcedWeight n a b H := by
  have h := coefficientWeight_congr_triangular n
    (fun i j ↦ triangleIncidence n i j (redRectangle a b) (fun u v ↦ u < v ∧ u < b ∧ v-u ≤ a))
    (fun i j ↦ 2*redForcedIncidence n i j a b) H
    (fun i j hij hjn ↦ red_rectangle_cancellation n i j a b hab hij hjn)
  rw [← triangleWeight_eq_coefficient, coefficientWeight_mul,
    ← neg_eq_iff_eq_neg.mpr (redForcedWeight_eq_coefficient n a b _),
    triangleWeight_triangular n _ _ H (by intros u v hp; exact hp.1) (by intros; omega)] at h
  have hr : redForcedWeight n a b (triangularHeight H) = redForcedWeight n a b H := by
    unfold redForcedWeight
    rw [endpointWeight_triangular n 0 1 _ H (by intros u v hp; have := hp.1; omega),
      endpointWeight_triangular n 1 1 _ H (by intros u v hp; have := hp.1; omega)]
  rw [hr] at h
  norm_num only at h
  linarith

/-- Deleting a complete forced red rectangle cancels its weight exactly. -/
theorem red_weight_cancellation (n a b : Nat) (U D : Nat → Nat → Prop)
    [DecidableRel U] [DecidableRel D] (H : Nat → Nat → ℝ)
    (hab : a+b ≤ n) (hU : ∀ u v, redRectangle a b u v → U u v)
    (hD : ∀ u v, u < v ∧ u < b ∧ v-u ≤ a → D u v) :
    triangleWeight n (fun u v ↦ U u v ∧ ¬redRectangle a b u v)
      (fun u v ↦ D u v ∧ ¬(u < v ∧ u < b ∧ v-u ≤ a)) H - redForcedWeight n a b H =
      triangleWeight n U D H := by
  have h := triangleWeight_partition n U D (redRectangle a b)
    (fun u v ↦ u < v ∧ u < b ∧ v-u ≤ a) H hU hD
  rw [red_triangle_weight n a b H hab] at h
  linarith

end FanIdentity.Full.PanelIncidence
