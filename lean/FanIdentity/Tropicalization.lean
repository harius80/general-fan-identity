import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Lattice

/-!
# Finite positive matching sums tropicalize to their largest score

This module proves the analytic step used at the end of Section 6. The
finite set may index any family of matchings. It does not prove that the
paper's recurrence is its particular matching partition function.
-/

namespace FanIdentity
open scoped BigOperators Topology
open Filter

variable {ι : Type*}

noncomputable def softMaximum (s : Finset ι) (w : ι → ℝ) (ε : ℝ) : ℝ :=
  ε * Real.log (∑ i ∈ s, Real.exp (w i / ε))

/-- Quantitative finite-sum bound; `m` is an attained upper bound. -/
theorem softMaximum_bounds (s : Finset ι) (w : ι → ℝ) (m ε : ℝ)
    (hε : 0 < ε) (hupper : ∀ i ∈ s, w i ≤ m)
    (hattained : ∃ i ∈ s, w i = m) :
    m ≤ softMaximum s w ε ∧
      softMaximum s w ε ≤ m + ε * Real.log (s.card : ℝ) := by
  classical
  obtain ⟨j, hj, heq⟩ := hattained
  have hs : s.Nonempty := ⟨j, hj⟩
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hlo : Real.exp (m / ε) ≤ ∑ i ∈ s, Real.exp (w i / ε) := by
    rw [← heq]
    exact Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (w i / ε)).le) hj
  have hpos : 0 < ∑ i ∈ s, Real.exp (w i / ε) :=
    lt_of_lt_of_le (Real.exp_pos _) hlo
  have hhi : (∑ i ∈ s, Real.exp (w i / ε)) ≤
      (s.card : ℝ) * Real.exp (m / ε) := by
    calc
      _ ≤ ∑ _i ∈ s, Real.exp (m / ε) :=
        Finset.sum_le_sum fun i hi ↦
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hupper i hi) hε.le)
      _ = _ := by simp
  have hlow := mul_le_mul_of_nonneg_left
    (Real.log_le_log (Real.exp_pos _) hlo) hε.le
  have hhigh := mul_le_mul_of_nonneg_left (Real.log_le_log hpos hhi) hε.le
  rw [Real.log_exp] at hlow
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hhigh
  have heps : ε * (m / ε) = m := by field_simp
  constructor
  · simpa [softMaximum, heps] using hlow
  · dsimp [softMaximum]
    nlinarith

/-- The limit is proved using the quantitative bound, not an assumed
tropicalization rule. The limit is taken through positive temperatures. -/
theorem softMaximum_tendsto (s : Finset ι) (w : ι → ℝ) (m : ℝ)
    (hupper : ∀ i ∈ s, w i ≤ m)
    (hattained : ∃ i ∈ s, w i = m) :
    Tendsto (softMaximum s w) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun ε : ℝ ↦ m + ε * Real.log (s.card : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    simpa using tendsto_const_nhds.add (hid.mul_const (Real.log (s.card : ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (softMaximum_bounds s w m ε hε hupper hattained).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (softMaximum_bounds s w m ε hε hupper hattained).2

/-- A two-term estimate, allowing the positive summands to depend on temperature. -/
theorem logAdd_bounds (ε a b : ℝ) (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    max (ε * Real.log a) (ε * Real.log b) ≤ ε * Real.log (a + b) ∧
    ε * Real.log (a + b) ≤
      max (ε * Real.log a) (ε * Real.log b) + ε * Real.log 2 := by
  have hsum : 0 < a + b := by linarith
  constructor
  · apply max_le
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log ha (by linarith)) hε.le
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hb (by linarith)) hε.le
  · rcases le_total a b with hab | hba
    · have hlogs := mul_le_mul_of_nonneg_left (Real.log_le_log ha hab) hε.le
      rw [max_eq_right hlogs]
      have hu := mul_le_mul_of_nonneg_left
        (Real.log_le_log hsum (show a + b ≤ 2 * b by linarith)) hε.le
      rw [Real.log_mul (by norm_num) hb.ne'] at hu
      nlinarith
    · have hlogs := mul_le_mul_of_nonneg_left (Real.log_le_log hb hba) hε.le
      rw [max_eq_left hlogs]
      have hu := mul_le_mul_of_nonneg_left
        (Real.log_le_log hsum (show a + b ≤ 2 * a by linarith)) hε.le
      rw [Real.log_mul (by norm_num) ha.ne'] at hu
      nlinarith

/-- Positive addition becomes maximum even for temperature-dependent summands. -/
theorem tropicalize_add (f g : ℝ → ℝ) (a b : ℝ)
    (hfpos : ∀ ε, 0 < ε → 0 < f ε) (hgpos : ∀ ε, 0 < ε → 0 < g ε)
    (hf : Tendsto (fun ε ↦ ε * Real.log (f ε)) (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hg : Tendsto (fun ε ↦ ε * Real.log (g ε)) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    Tendsto (fun ε ↦ ε * Real.log (f ε + g ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (max a b)) := by
  have hm := hf.max hg
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun ε ↦ max (ε * Real.log (f ε)) (ε * Real.log (g ε)) +
      ε * Real.log 2) (𝓝[>] (0 : ℝ)) (𝓝 (max a b)) := by
    simpa using hm.add (hid.mul_const (Real.log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hu
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (logAdd_bounds ε (f ε) (g ε) hε (hfpos ε hε) (hgpos ε hε)).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (logAdd_bounds ε (f ε) (g ε) hε (hfpos ε hε) (hgpos ε hε)).2

/-- A finite expression built without subtraction before tropicalization. -/
inductive PositiveExpr (V : Type*) where
  | seed : V → PositiveExpr V
  | add : PositiveExpr V → PositiveExpr V → PositiveExpr V
  | mul : PositiveExpr V → PositiveExpr V → PositiveExpr V
  | div : PositiveExpr V → PositiveExpr V → PositiveExpr V

namespace PositiveExpr
variable {V : Type*}

noncomputable def eval (h : V → ℝ) (ε : ℝ) : PositiveExpr V → ℝ
  | .seed v => Real.exp (h v / ε)
  | .add e f => eval h ε e + eval h ε f
  | .mul e f => eval h ε e * eval h ε f
  | .div e f => eval h ε e / eval h ε f

noncomputable def tropical (h : V → ℝ) : PositiveExpr V → ℝ
  | .seed v => h v
  | .add e f => max (tropical h e) (tropical h f)
  | .mul e f => tropical h e + tropical h f
  | .div e f => tropical h e - tropical h f

theorem eval_positive (h : V → ℝ) (ε : ℝ) (e : PositiveExpr V) :
    0 < e.eval h ε := by
  induction e with
  | seed v => exact Real.exp_pos _
  | add e f he hf => exact add_pos he hf
  | mul e f he hf => exact mul_pos he hf
  | div e f he hf => exact div_pos he hf

/-- Every finite subtraction-free recurrence expression tropicalizes.
This establishes the analytic induction for a finite sweep, but does not
construct the sweep or identify its matching graph. -/
theorem tropicalization (h : V → ℝ) (e : PositiveExpr V) :
    Tendsto (fun ε ↦ ε * Real.log (e.eval h ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (e.tropical h)) := by
  induction e with
  | seed v =>
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [eval, tropical, Real.log_exp]
    have he : ε ≠ 0 := ne_of_gt hε
    field_simp
  | add e f he hf =>
    exact tropicalize_add (fun ε ↦ e.eval h ε) (fun ε ↦ f.eval h ε)
      (e.tropical h) (f.tropical h)
      (fun ε _ ↦ eval_positive h ε e) (fun ε _ ↦ eval_positive h ε f) he hf
  | mul e f he hf =>
    apply (he.add hf).congr'
    filter_upwards [] with ε
    dsimp [eval]
    rw [Real.log_mul (eval_positive h ε e).ne' (eval_positive h ε f).ne']
    ring
  | div e f he hf =>
    apply (he.sub hf).congr'
    filter_upwards [] with ε
    dsimp [eval]
    rw [Real.log_div (eval_positive h ε e).ne' (eval_positive h ε f).ne']
    ring

end PositiveExpr

end FanIdentity
