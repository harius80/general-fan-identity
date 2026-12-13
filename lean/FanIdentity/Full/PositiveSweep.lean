import FanIdentity.Full.RecurrenceUniqueness
import FanIdentity.Tropicalization

/-! Positivity, uniqueness, and tropicalization of the full concrete fan sweep. -/

namespace FanIdentity.Full
open scoped Topology
open Filter

noncomputable def positiveCombine (a b c d e : ℝ) : ℝ := (a * b + c * d) / e
noncomputable def tropicalCombine (a b c d e : ℝ) : ℝ := max (a + b) (c + d) - e

/-- The unsolved polynomial relation, so positivity is not assumed at new sites. -/
def SatisfiesPositiveFanRelations (d : Nat) (n : Int) (X : IntegerPoint → ℝ) : Prop :=
  ∀ q, OnSimplex d n q → ∀ u v,
    1 ≤ u → u + 1 < v → v < d → 0 < q u → 0 < q v →
    X q * X (pointMove (pointMove q u 0) v (v - 1)) =
      X (pointMove q v 0) * X (pointMove q u (v - 1)) +
      X (pointMove q u 0) * X (pointMove q v (v - 1))

theorem positiveFanRelations_positive (d : Nat) (n : Int) (X : IntegerPoint → ℝ)
    (hX : SatisfiesPositiveFanRelations d n X)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q → 0 < X q)
    {q : IntegerPoint} (hq : OnSimplex d n q) : 0 < X q := by
  apply fanSweep_induction d n (fun q ↦ 0 < X q) hseed ?_ hq
  intro q hq u v hu huv hv hqu hqv hA hB hC hD hE
  apply (mul_pos_iff_of_pos_right hE).mp
  rw [hX q hq u v hu huv hv hqu hqv]
  exact add_pos (mul_pos hA hB) (mul_pos hC hD)

theorem positiveFanRelations_sweep (d : Nat) (n : Int) (X : IntegerPoint → ℝ)
    (hX : SatisfiesPositiveFanRelations d n X)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q → 0 < X q) :
    SatisfiesFanSweep d n positiveCombine X := by
  intro q hq u v hu huv hv hqu hqv
  have hC := pointMove_valid hq (by omega : u < d) (by omega : 0 < d) hqu
  have hCv : 0 < pointMove q u 0 v := by
    have hvu : v ≠ u := by omega
    have hv0 : v ≠ 0 := by omega
    simpa [pointMove, hvu, hv0] using hqv
  have hE := pointMove_valid hC hv (by omega : v - 1 < d) hCv
  have hpos := positiveFanRelations_positive d n X hX hseed hE
  exact (eq_div_iff hpos.ne').mpr (hX q hq u v hu huv hv hqu hqv)

/-- Polynomial solutions with positive fan data are uniquely determined, even
without assuming positivity away from the fan. -/
theorem positiveFanRelations_unique (d : Nat) (n : Int) (X Y : IntegerPoint → ℝ)
    (hX : SatisfiesPositiveFanRelations d n X)
    (hY : SatisfiesPositiveFanRelations d n Y)
    (hpos : ∀ q, OnSimplex d n q → IsFanSeed q → 0 < X q)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q → X q = Y q)
    {q : IntegerPoint} (hq : OnSimplex d n q) : X q = Y q := by
  have hYpos : ∀ q, OnSimplex d n q → IsFanSeed q → 0 < Y q := by
    intro q hq hs
    rw [← hseed q hq hs]
    exact hpos q hq hs
  exact fanSweep_unique d n positiveCombine X Y
    (positiveFanRelations_sweep d n X hX hpos)
    (positiveFanRelations_sweep d n Y hY hYpos) hseed hq

/-- One actual positive update tends to the corresponding tropical update. -/
theorem tropicalize_positiveCombine (a b c d e : ℝ → ℝ) (A B C D E : ℝ)
    (ha : ∀ ε, 0 < ε → 0 < a ε) (hb : ∀ ε, 0 < ε → 0 < b ε)
    (hc : ∀ ε, 0 < ε → 0 < c ε) (hd : ∀ ε, 0 < ε → 0 < d ε)
    (he : ∀ ε, 0 < ε → 0 < e ε)
    (hA : Tendsto (fun ε ↦ ε * Real.log (a ε)) (𝓝[>] (0 : ℝ)) (𝓝 A))
    (hB : Tendsto (fun ε ↦ ε * Real.log (b ε)) (𝓝[>] (0 : ℝ)) (𝓝 B))
    (hC : Tendsto (fun ε ↦ ε * Real.log (c ε)) (𝓝[>] (0 : ℝ)) (𝓝 C))
    (hD : Tendsto (fun ε ↦ ε * Real.log (d ε)) (𝓝[>] (0 : ℝ)) (𝓝 D))
    (hE : Tendsto (fun ε ↦ ε * Real.log (e ε)) (𝓝[>] (0 : ℝ)) (𝓝 E)) :
    Tendsto (fun ε ↦ ε * Real.log (positiveCombine (a ε) (b ε) (c ε) (d ε) (e ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (tropicalCombine A B C D E)) := by
  have hab : Tendsto (fun ε ↦ ε * Real.log (a ε * b ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (A + B)) := by
    apply (hA.add hB).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.log_mul (ha ε hε).ne' (hb ε hε).ne', mul_add]
  have hcd : Tendsto (fun ε ↦ ε * Real.log (c ε * d ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (C + D)) := by
    apply (hC.add hD).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.log_mul (hc ε hε).ne' (hd ε hε).ne', mul_add]
  have hsum := FanIdentity.tropicalize_add
    (fun ε ↦ a ε * b ε) (fun ε ↦ c ε * d ε) (A + B) (C + D)
    (fun ε hε ↦ mul_pos (ha ε hε) (hb ε hε))
    (fun ε hε ↦ mul_pos (hc ε hε) (hd ε hε)) hab hcd
  apply (hsum.sub hE).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  dsimp [positiveCombine]
  rw [Real.log_div (add_pos (mul_pos (ha ε hε) (hb ε hε))
    (mul_pos (hc ε hε) (hd ε hε))).ne' (he ε hε).ne', mul_sub]

/-- Tropicalization at every simplex site follows from the concrete sweep;
only the fan values need to have their desired limits specified. -/
theorem fanSweep_tropicalization (d : Nat) (n : Int)
    (X : ℝ → IntegerPoint → ℝ) (h : IntegerPoint → ℝ)
    (hX : ∀ ε, 0 < ε → SatisfiesPositiveFanRelations d n (X ε))
    (hpos : ∀ ε, 0 < ε → ∀ q, OnSimplex d n q → IsFanSeed q → 0 < X ε q)
    (hh : SatisfiesFanSweep d n tropicalCombine h)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q →
      Tendsto (fun ε ↦ ε * Real.log (X ε q)) (𝓝[>] (0 : ℝ)) (𝓝 (h q)))
    {q : IntegerPoint} (hq : OnSimplex d n q) :
    Tendsto (fun ε ↦ ε * Real.log (X ε q)) (𝓝[>] (0 : ℝ)) (𝓝 (h q)) := by
  apply fanSweep_induction d n
    (fun q ↦ Tendsto (fun ε ↦ ε * Real.log (X ε q)) (𝓝[>] (0 : ℝ)) (𝓝 (h q)))
    hseed ?_ hq
  intro q hq u v hu huv hv hqu hqv hA hB hC hD hE
  have hAv := pointMove_valid hq hv (by omega : 0 < d) hqv
  have hBv := pointMove_valid hq (by omega : u < d) (by omega : v - 1 < d) hqu
  have hCv := pointMove_valid hq (by omega : u < d) (by omega : 0 < d) hqu
  have hDv := pointMove_valid hq hv (by omega : v - 1 < d) hqv
  have hCvpos : 0 < pointMove q u 0 v := by
    have hvu : v ≠ u := by omega
    have hv0 : v ≠ 0 := by omega
    simpa [pointMove, hvu, hv0] using hqv
  have hEv := pointMove_valid hCv hv (by omega : v - 1 < d) hCvpos
  have pos (r : IntegerPoint) (hr : OnSimplex d n r) :
      ∀ ε, 0 < ε → 0 < X ε r := by
    intro ε hε
    exact positiveFanRelations_positive d n (X ε) (hX ε hε) (hpos ε hε) hr
  have hlim := tropicalize_positiveCombine
    (fun ε ↦ X ε (pointMove q v 0)) (fun ε ↦ X ε (pointMove q u (v - 1)))
    (fun ε ↦ X ε (pointMove q u 0)) (fun ε ↦ X ε (pointMove q v (v - 1)))
    (fun ε ↦ X ε (pointMove (pointMove q u 0) v (v - 1)))
    _ _ _ _ _ (pos _ hAv) (pos _ hBv) (pos _ hCv) (pos _ hDv) (pos _ hEv)
    hA hB hC hD hE
  rw [← hh q hq u v hu huv hv hqu hqv] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [positiveFanRelations_sweep d n (X ε) (hX ε hε) (hpos ε hε)
    q hq u v hu huv hv hqu hqv]

end FanIdentity.Full
