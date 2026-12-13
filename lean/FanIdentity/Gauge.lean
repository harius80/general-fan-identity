import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Ring

/-!
# Finite matching gauges and the local real-weight identities

A perfect bipartite matching is an equivalence `B ≃ W`, with an optional
allowed-edge predicate.  Thus every black and every white vertex is used
exactly once; this coverage is proved by reindexing a finite sum along the
equivalence, rather than assumed as a numerical identity.

The results below apply to arbitrary finite bipartite graphs.  They establish
gauge invariance and the shift of the maximum, and check the real algebra of
the red/nonred lozenge and seam weights from Section 6 of the note.  They do
not assert that a particular geometric graph has been constructed correctly
or prove the global octahedron-recurrence/matching identity.
-/

namespace FanIdentity.Gauge

open scoped BigOperators

variable {B W : Type*} [Fintype B] [Fintype W]

/-- A matching is legal when every edge selected by the bijection is allowed. -/
def Legal (allowed : B → W → Prop) (M : B ≃ W) : Prop :=
  ∀ b, allowed b (M b)

/-- The sum of the edge weights in a perfect matching. -/
noncomputable def matchingScore (w : B → W → ℝ) (M : B ≃ W) : ℝ :=
  ∑ b, w b (M b)

/-- Add one potential for each endpoint of an edge. -/
def gaugeWeight (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ) : B → W → ℝ :=
  fun b c => w b c + φ b + ψ c

/-- The total vertex potential, independent of the chosen matching. -/
noncomputable def potentialTotal (φ : B → ℝ) (ψ : W → ℝ) : ℝ :=
  (∑ b, φ b) + ∑ c, ψ c

/-- The bijection uses each white vertex exactly once. -/
theorem sum_white_potential (M : B ≃ W) (ψ : W → ℝ) :
    (∑ b, ψ (M b)) = ∑ c, ψ c :=
  M.sum_comp ψ

/-- For every perfect matching, gauging adds the same total vertex potential. -/
theorem matchingScore_gauge (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ)
    (M : B ≃ W) :
    matchingScore (gaugeWeight w φ ψ) M =
      matchingScore w M + potentialTotal φ ψ := by
  simp only [matchingScore, gaugeWeight, potentialTotal, Finset.sum_add_distrib,
    sum_white_potential, add_assoc]

/-- The change in score is independent of the matching. -/
theorem gauge_score_increment (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ)
    (M : B ≃ W) :
    matchingScore (gaugeWeight w φ ψ) M - matchingScore w M =
      potentialTotal φ ψ := by
  rw [matchingScore_gauge]
  ring

/-- In particular the increment agrees for any two legal or unrestricted matchings. -/
theorem gauge_increment_independent (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ)
    (M N : B ≃ W) :
    matchingScore (gaugeWeight w φ ψ) M - matchingScore w M =
      matchingScore (gaugeWeight w φ ψ) N - matchingScore w N := by
  rw [gauge_score_increment, gauge_score_increment]

/-- All score differences are unchanged by a vertex gauge. -/
theorem gauge_preserves_score_difference (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ)
    (M N : B ≃ W) :
    matchingScore (gaugeWeight w φ ψ) M - matchingScore (gaugeWeight w φ ψ) N =
      matchingScore w M - matchingScore w N := by
  rw [matchingScore_gauge, matchingScore_gauge]
  ring

/-- Gauging preserves the comparison of any two matching scores. -/
theorem gauge_score_le_iff (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ)
    (M N : B ≃ W) :
    matchingScore (gaugeWeight w φ ψ) M ≤ matchingScore (gaugeWeight w φ ψ) N ↔
      matchingScore w M ≤ matchingScore w N := by
  simp only [matchingScore_gauge, add_le_add_iff_right]

/-- Therefore exactly the same matchings maximize the score on any allowed set. -/
theorem gauge_argmax_iff (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ)
    (S : Set (B ≃ W)) (M : B ≃ W) :
    (∀ N ∈ S, matchingScore (gaugeWeight w φ ψ) N ≤
      matchingScore (gaugeWeight w φ ψ) M) ↔
      (∀ N ∈ S, matchingScore w N ≤ matchingScore w M) := by
  simp only [gauge_score_le_iff]

/-- The maximum value over an arbitrary allowed matching set shifts by the
total potential.  `IsGreatest` includes both attainment and the upper bound. -/
theorem isGreatest_gauge_iff (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ)
    (S : Set (B ≃ W)) (z : ℝ) :
    IsGreatest (matchingScore (gaugeWeight w φ ψ) '' S) (z + potentialTotal φ ψ) ↔
      IsGreatest (matchingScore w '' S) z := by
  constructor
  · rintro ⟨hz, hupper⟩
    constructor
    · rcases hz with ⟨M, hM, hMz⟩
      refine ⟨M, hM, ?_⟩
      rw [matchingScore_gauge] at hMz
      exact add_right_cancel hMz
    · intro x hx
      rcases hx with ⟨M, hM, rfl⟩
      have hle := hupper (show matchingScore (gaugeWeight w φ ψ) M ∈
        matchingScore (gaugeWeight w φ ψ) '' S from ⟨M, hM, rfl⟩)
      rw [matchingScore_gauge] at hle
      exact le_of_add_le_add_right hle
  · rintro ⟨hz, hupper⟩
    constructor
    · rcases hz with ⟨M, hM, hMz⟩
      refine ⟨M, hM, ?_⟩
      rw [matchingScore_gauge, hMz]
    · intro x hx
      rcases hx with ⟨M, hM, rfl⟩
      rw [matchingScore_gauge]
      exact (add_le_add_iff_right (potentialTotal φ ψ)).mpr (hupper ⟨M, hM, rfl⟩)

/-- Specialization of the maximum-shift theorem to a finite bipartite graph. -/
theorem legal_maximum_gauge (allowed : B → W → Prop)
    (w : B → W → ℝ) (φ : B → ℝ) (ψ : W → ℝ) (z : ℝ)
    (hz : IsGreatest (matchingScore w '' {M | Legal allowed M}) z) :
    IsGreatest (matchingScore (gaugeWeight w φ ψ) '' {M | Legal allowed M})
      (z + potentialTotal φ ψ) :=
  (isGreatest_gauge_iff w φ ψ {M | Legal allowed M} z).mpr hz

omit [Fintype W] in
/-- Any nonempty finite list of legal matchings has an attained maximum;
no existence of a matching for a particular geometric graph is assumed. -/
theorem finite_matching_maximum_exists (w : B → W → ℝ)
    (S : Finset (B ≃ W)) (hS : S.Nonempty) :
    ∃ M ∈ S, ∀ N ∈ S, matchingScore w N ≤ matchingScore w M := by
  exact Finset.exists_max_image S (matchingScore w) hS

/-- Red lozenges: their two triangle potentials cancel their raw weight. -/
theorem red_lozenge_weight (x y : ℝ) :
    -(x + y) + (x + y) / 2 + (x + y) / 2 = 0 := by
  ring

/-- One nonred orientation: the remaining weight is the symmetric half-rhombus weight. -/
theorem blue_lozenge_weight (a₁ a₂ o₁ o₂ : ℝ) :
    -(o₁ + o₂) + (a₁ + o₁) / 2 + (a₂ + o₂) / 2 =
      (a₁ + a₂ - o₁ - o₂) / 2 := by
  ring

/-- The other nonred orientation has the identical symmetric weight. -/
theorem green_lozenge_weight (a₁ a₂ o₁ o₂ : ℝ) :
    -(o₁ + o₂) + (a₁ + o₂) / 2 + (a₂ + o₁) / 2 =
      (a₁ + a₂ - o₁ - o₂) / 2 := by
  ring

/-- Agreement with the convention in which the rhombus bracket is divided by three. -/
theorem half_weight_eq_three_halves_third (a₁ a₂ o₁ o₂ : ℝ) :
    (a₁ + a₂ - o₁ - o₂) / 2 =
      (3 / 2 : ℝ) * ((a₁ + a₂ - o₁ - o₂) / 3) := by
  ring

/-- Triangle plus connector potential is the assigned seam singleton weight. -/
theorem seam_singleton_weight (x y : ℝ) :
    (x + y) / 2 - y = (x - y) / 2 := by
  ring

/-- The same calculation on the opposite bank, using compatibility of seam heights. -/
theorem seam_singleton_compatible (x y z : ℝ) (hcompat : z = y) :
    (z + x) / 2 - y = (x - y) / 2 := by
  rw [hcompat]
  ring

end FanIdentity.Gauge
