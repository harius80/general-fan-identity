import FanIdentity.Full.ExponentialFlags

/-! Existence of the tropical fan extension from arbitrary real seed
data, obtained from the concrete positive flag solution. -/
set_option autoImplicit false
namespace FanIdentity.Full
open scoped Topology
open scoped BigOperators
open Filter
attribute [local instance] Classical.propDecidable

theorem positiveFan_limits_exist (d : Nat) (n : Int)
    (X : ℝ → IntegerPoint → ℝ)
    (hX : ∀ ε, 0<ε → SatisfiesPositiveFanRelations d n (X ε))
    (hpos : ∀ ε, 0<ε → ∀ q, OnSimplex d n q → 0<X ε q)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q →
      ∃ l, Tendsto (fun ε => ε*Real.log (X ε q)) (𝓝[>] (0:ℝ)) (𝓝 l))
    {q : IntegerPoint} (hq : OnSimplex d n q) :
    ∃ l, Tendsto (fun ε => ε*Real.log (X ε q)) (𝓝[>] (0:ℝ)) (𝓝 l) := by
  apply fanSweep_induction d n
    (fun q => ∃ l, Tendsto (fun ε => ε*Real.log (X ε q)) (𝓝[>] (0:ℝ)) (𝓝 l))
    hseed _ hq
  intro q hq u v hu huv hv hqu hqv hA hB hC hD hE
  obtain ⟨A,hA⟩ := hA
  obtain ⟨B,hB⟩ := hB
  obtain ⟨C,hC⟩ := hC
  obtain ⟨D,hD⟩ := hD
  obtain ⟨E,hE⟩ := hE
  have hAv := pointMove_valid hq hv (by omega : 0<d) hqv
  have hBv := pointMove_valid hq (by omega : u<d) (by omega : v-1<d) hqu
  have hCv := pointMove_valid hq (by omega : u<d) (by omega : 0<d) hqu
  have hDv := pointMove_valid hq hv (by omega : v-1<d) hqv
  have hCvpos : 0 < pointMove q u 0 v := by
    simpa [pointMove,show v≠u by omega,show v≠0 by omega] using hqv
  have hEv := pointMove_valid hCv hv (by omega : v-1<d) hCvpos
  have pos (r : IntegerPoint) (hr : OnSimplex d n r) := fun ε hε => hpos ε hε r hr
  refine ⟨tropicalCombine A B C D E,?_⟩
  have hl := tropicalize_positiveCombine
    (fun ε => X ε (pointMove q v 0)) (fun ε => X ε (pointMove q u (v-1)))
    (fun ε => X ε (pointMove q u 0)) (fun ε => X ε (pointMove q v (v-1)))
    (fun ε => X ε (pointMove (pointMove q u 0) v (v-1)))
    A B C D E (pos _ hAv) (pos _ hBv) (pos _ hCv) (pos _ hDv) (pos _ hEv)
    hA hB hC hD hE
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [positiveFanRelations_sweep d n (X ε) (hX ε hε)
    (fun p hp _ => hpos ε hε p hp) q hq u v hu huv hv hqu hqv]

theorem limits_satisfy_fanSweep (d : Nat) (n : Int)
    (X : ℝ → IntegerPoint → ℝ) (H : IntegerPoint → ℝ)
    (hX : ∀ ε, 0<ε → SatisfiesPositiveFanRelations d n (X ε))
    (hpos : ∀ ε, 0<ε → ∀ q, OnSimplex d n q → 0<X ε q)
    (hlim : ∀ q, OnSimplex d n q →
      Tendsto (fun ε => ε*Real.log (X ε q)) (𝓝[>] (0:ℝ)) (𝓝 (H q))) :
    SatisfiesFanSweep d n tropicalCombine H := by
  intro q hq u v hu huv hv hqu hqv
  have hAv := pointMove_valid hq hv (by omega : 0<d) hqv
  have hBv := pointMove_valid hq (by omega : u<d) (by omega : v-1<d) hqu
  have hCv := pointMove_valid hq (by omega : u<d) (by omega : 0<d) hqu
  have hDv := pointMove_valid hq hv (by omega : v-1<d) hqv
  have hCvpos : 0 < pointMove q u 0 v := by
    simpa [pointMove,show v≠u by omega,show v≠0 by omega] using hqv
  have hEv := pointMove_valid hCv hv (by omega : v-1<d) hCvpos
  have pos (r : IntegerPoint) (hr : OnSimplex d n r) := fun ε hε => hpos ε hε r hr
  have hl := tropicalize_positiveCombine
    (fun ε => X ε (pointMove q v 0)) (fun ε => X ε (pointMove q u (v-1)))
    (fun ε => X ε (pointMove q u 0)) (fun ε => X ε (pointMove q v (v-1)))
    (fun ε => X ε (pointMove (pointMove q u 0) v (v-1)))
    _ _ _ _ _ (pos _ hAv) (pos _ hBv) (pos _ hCv) (pos _ hDv) (pos _ hEv)
    (hlim _ hAv) (hlim _ hBv) (hlim _ hCv) (hlim _ hDv) (hlim _ hEv)
  apply tendsto_nhds_unique (hlim q hq)
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [positiveFanRelations_sweep d n (X ε) (hX ε hε)
    (fun p hp _ => hpos ε hε p hp) q hq u v hu huv hv hqu hqv]

noncomputable def tropicalExtension (k n : Nat) (h : IntegerPoint → ℝ)
    (q : IntegerPoint) : ℝ :=
  if hl : ∃ l, Tendsto (fun ε => ε*Real.log (exponentialFlag k n h ε q))
      (𝓝[>] (0:ℝ)) (𝓝 l) then hl.choose else 0

theorem tropicalExtension_limit {k n : Nat} (hk : 1≤k) (h : IntegerPoint → ℝ)
    {q : IntegerPoint} (hq : OnSimplex (k+2) n q) :
    Tendsto (fun ε => ε*Real.log (exponentialFlag k n h ε q))
      (𝓝[>] (0:ℝ)) (𝓝 (tropicalExtension k n h q)) := by
  have hl := positiveFan_limits_exist (k+2) n (exponentialFlag k n h)
    (fun ε _ => concreteFlag_relations _ _ _ _)
    (fun ε _ p hp => exponentialFlag_positive hk h ε hp) (by
      intro p hp hs
      refine ⟨h p,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [exponentialFlag_seed hk h ε hp hs,Real.log_exp]
      exact (mul_div_cancel₀ (h p) (ne_of_gt hε)).symm.trans (by ring)) hq
  unfold tropicalExtension
  rw [dif_pos hl]
  exact hl.choose_spec

theorem tropicalExtension_seed {k n : Nat} (hk : 1≤k) (h : IntegerPoint → ℝ)
    {q : IntegerPoint} (hq : OnSimplex (k+2) n q) (hs : IsFanSeed q) :
    tropicalExtension k n h q = h q := by
  apply tendsto_nhds_unique (tropicalExtension_limit hk h hq)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [exponentialFlag_seed hk h ε hq hs,Real.log_exp]
  exact (mul_div_cancel₀ (h q) (ne_of_gt hε)).symm.trans (by ring)

theorem tropicalExtension_sweep {k n : Nat} (hk : 1≤k) (h : IntegerPoint → ℝ) :
    SatisfiesFanSweep (k+2) n tropicalCombine (tropicalExtension k n h) := by
  apply limits_satisfy_fanSweep (k+2) n (exponentialFlag k n h) _
    (fun ε _ => concreteFlag_relations _ _ _ _)
    (fun ε _ p hp => exponentialFlag_positive hk h ε hp)
    (fun q hq => tropicalExtension_limit hk h hq)

theorem tropicalExtension_unique {k n : Nat} (hk : 1≤k) (h H : IntegerPoint → ℝ)
    (hH : SatisfiesFanSweep (k+2) n tropicalCombine H)
    (hseed : ∀ q, OnSimplex (k+2) n q → IsFanSeed q → H q=h q)
    {q : IntegerPoint} (hq : OnSimplex (k+2) n q) : H q=tropicalExtension k n h q := by
  apply fanSweep_unique (k+2) n tropicalCombine H (tropicalExtension k n h)
    hH (tropicalExtension_sweep hk h) _ hq
  intro p hp hs
  rw [hseed p hp hs,tropicalExtension_seed hk h hp hs]

theorem fanPanelPoint_valid {k n t i j : Nat} (ht : t<k) (hi : i≤j) (hj : j≤n) :
    OnSimplex (k+2) n (fanPanelPoint n t i j) := by
  refine ⟨?_,?_,?_⟩
  · intro c
    simp only [fanPanelPoint]
    split_ifs <;> omega
  · intro c hc
    simp [fanPanelPoint,show c≠0 by omega,show c≠t+1 by omega,show c≠t+2 by omega]
  · have heq : fanPanelPoint n t i j = fun c =>
        (if c=0 then ((n-j:Nat):Int) else 0) +
        (if c=t+1 then ((j-i:Nat):Int) else 0) +
        (if c=t+2 then (i:Int) else 0) := by
      funext c
      simp only [fanPanelPoint]
      split_ifs <;> omega
    rw [heq]
    simp only [Finset.sum_add_distrib]
    simp [Finset.mem_range,show t+1<k+2 by omega,show t+2<k+2 by omega]
    omega

theorem fanPanelPoint_seed (n t i j : Nat) : IsFanSeed (fanPanelPoint n t i j) := by
  refine ⟨t+1,t+2,by omega,?_⟩
  intro c hc hout
  simp [fanPanelPoint,hc,show c≠t+1 by omega,show c≠t+2 by omega]

theorem tropicalExtension_panel {k n : Nat} (hk : 1≤k) (h : IntegerPoint → ℝ)
    {t i j : Nat} (ht : t<k) (hi : i≤j) (hj : j≤n) :
    tropicalExtension k n h (fanPanelPoint n t i j) = h (fanPanelPoint n t i j) :=
  tropicalExtension_seed hk h (fanPanelPoint_valid ht hi hj) (fanPanelPoint_seed n t i j)

end FanIdentity.Full
