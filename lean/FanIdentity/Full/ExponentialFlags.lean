import FanIdentity.Full.ConcreteFlags

namespace FanIdentity.Full

open scoped Topology
open Filter

/-- A positive exponential, as a unit, so all path-network divisions are
defined independently of limiting arguments. -/
noncomputable def expUnit (v : ℝ) : ℝˣ := Units.mk0 (Real.exp v) (Real.exp_ne_zero v)

@[simp] theorem expUnit_coe (v : ℝ) : (expUnit v : ℝ) = Real.exp v := rfl

noncomputable def exponentialPanels (n : Nat) (h : IntegerPoint → ℝ) (ε : ℝ)
    (t i j : Nat) : ℝˣ := expUnit (h (fanPanelPoint n t i j) / ε)

noncomputable def exponentialSpokes (n : Nat) (h : IntegerPoint → ℝ) (ε : ℝ)
    (t j : Nat) : ℝˣ := expUnit (h (fanSpokePoint n t j) / ε)

theorem exponentialPanels_left (n : Nat) (h : IntegerPoint → ℝ) (ε : ℝ) :
    ∀ t j, j ≤ n → exponentialPanels n h ε t 0 j = exponentialSpokes n h ε t j := by
  intro t j hj
  simp only [exponentialPanels, exponentialSpokes, fanPanelPoint_left]

theorem exponentialPanels_right (n : Nat) (h : IntegerPoint → ℝ) (ε : ℝ) :
    ∀ t j, j ≤ n → exponentialPanels n h ε t j j = exponentialSpokes n h ε (t + 1) j := by
  intro t j hj
  simp only [exponentialPanels, exponentialSpokes, fanPanelPoint_right]

noncomputable def exponentialFlag (k n : Nat) (h : IntegerPoint → ℝ) (ε : ℝ) :
    IntegerPoint → ℝ :=
  concreteFlag k n (exponentialPanels n h ε) (exponentialSpokes n h ε)

/-- The concrete flag solution agrees exactly with the exponential of `h`
on every fan seed, including boundary and degenerate seed points. -/
theorem exponentialFlag_seed {k n : Nat} (hk : 1 ≤ k)
    (h : IntegerPoint → ℝ) (ε : ℝ) {q : IntegerPoint}
    (hq : OnSimplex (k + 2) n q) (hs : IsFanSeed q) :
    exponentialFlag k n h ε q = Real.exp (h q / ε) := by
  obtain ⟨a, ha⟩ := fanSeed_supported_triangle hk hq hs
  unfold exponentialFlag
  rw [concreteFlag_triangle _ _ (exponentialPanels_left n h ε)
    (exponentialPanels_right n h ε) hq a ha]
  change Real.exp (h (fanPanelPoint n a.val (q (a.val + 2)).toNat
    ((q (a.val + 1)).toNat + (q (a.val + 2)).toNat)) / ε) = _
  rw [← fanSeed_eq_panelPoint hq a ha]

theorem exponentialFlag_positive {k n : Nat} (hk : 1 ≤ k)
    (h : IntegerPoint → ℝ) (ε : ℝ) {q : IntegerPoint}
    (hq : OnSimplex (k + 2) n q) : 0 < exponentialFlag k n h ε q := by
  apply concreteFlag_positive hk _ _ (exponentialPanels_left n h ε)
    (exponentialPanels_right n h ε) _ hq
  intro t i j ht hi hj
  exact Real.exp_pos _

/-- Full tropicalization of the actual path-network flag determinant.
The only hypothesis about `h` is the concrete tropical octahedron sweep;
no determinant, path formula, seed agreement, or limiting identity is
assumed. -/
theorem exponentialFlag_tropicalization {k n : Nat} (hk : 1 ≤ k)
    (h : IntegerPoint → ℝ) (hh : SatisfiesFanSweep (k + 2) n tropicalCombine h)
    {q : IntegerPoint} (hq : OnSimplex (k + 2) n q) :
    Tendsto (fun ε => ε * Real.log (exponentialFlag k n h ε q))
      (𝓝[>] (0 : ℝ)) (𝓝 (h q)) := by
  apply fanSweep_tropicalization (k + 2) n (exponentialFlag k n h) h
    (fun ε _ => concreteFlag_relations _ _ _ _) _ hh _ hq
  · intro ε hε p hp hs
    exact exponentialFlag_positive hk h ε hp
  · intro p hp hs
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [exponentialFlag_seed hk h ε hp hs, Real.log_exp]
    exact (mul_div_cancel₀ (h p) (ne_of_gt hε)).symm.trans (by ring)

end FanIdentity.Full
