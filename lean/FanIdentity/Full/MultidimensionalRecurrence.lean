import FanIdentity.Full.TropicalExistence

namespace FanIdentity.Full

open scoped BigOperators Topology
open Filter FlagDeterminants

/-- All ordered octahedra, not only those selected by the fan sweep. -/
def SatisfiesPositiveOctahedra (d : Nat) (n : Int) (X : IntegerPoint → ℝ) : Prop :=
  ∀ q, OnSimplex d (n - 2) q → ∀ i j r s : Fin d, i < j → j < r → r < s →
    X (addPair q i.val r.val) * X (addPair q j.val s.val) =
      X (addPair q i.val j.val) * X (addPair q r.val s.val) +
      X (addPair q i.val s.val) * X (addPair q j.val r.val)

def SatisfiesTropicalOctahedra (d : Nat) (n : Int) (h : IntegerPoint → ℝ) : Prop :=
  ∀ q, OnSimplex d (n - 2) q → ∀ i j r s : Fin d, i < j → j < r → r < s →
    h (addPair q i.val r.val) + h (addPair q j.val s.val) =
      max (h (addPair q i.val j.val) + h (addPair q r.val s.val))
        (h (addPair q i.val s.val) + h (addPair q j.val r.val))

theorem addPair_valid {d : Nat} {n : Int} {q : IntegerPoint}
    (hq : OnSimplex d n q) (a b : Fin d) :
    OnSimplex d (n + 2) (addPair q a.val b.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have ht := hq.1 t
    simp only [addPair]
    split_ifs <;> omega
  · intro t ht
    have hta : t ≠ a.val := by have := a.isLt; omega
    have htb : t ≠ b.val := by have := b.isLt; omega
    simp [addPair, hta, htb, hq.2.1 t ht]
  · simp only [addPair, Finset.sum_add_distrib]
    simp [Finset.mem_range, a.isLt, b.isLt, hq.2.2]
    ring

theorem removePair_valid {d : Nat} {n : Int} {q : IntegerPoint}
    (hq : OnSimplex d n q) (u v : Nat) (hu : u < d) (hv : v < d)
    (huv : u ≠ v) (hqu : 0 < q u) (hqv : 0 < q v) :
    OnSimplex d (n - 2) (removePair q u v) := by
  refine ⟨removePair_nonnegative q hq.1 u v huv hqu hqv, ?_, ?_⟩
  · intro t ht
    simp [removePair, hq.2.1 t ht, show t ≠ u by omega, show t ≠ v by omega]
  · have hs := removePair_sum hq u v hu hv
    rw [Fin.sum_univ_eq_sum_range] at hs
    exact hs

/-- Every full octahedron solution obeys the selected fan sweep. This
makes the previously proved sweep uniqueness a uniqueness theorem for
the usual full multidimensional recurrence as well. -/
theorem tropicalOctahedra_sweep {d : Nat} {n : Int} {h : IntegerPoint → ℝ}
    (hh : SatisfiesTropicalOctahedra d n h) :
    SatisfiesFanSweep d n tropicalCombine h := by
  intro q hq u v hu huv hv hqu hqv
  have huD : u < d := by omega
  have hL := removePair_valid hq u v huD hv (by omega) hqu hqv
  have he := hh (removePair q u v) hL
    ⟨0, by omega⟩ ⟨u, huD⟩ ⟨v - 1, by omega⟩ ⟨v, hv⟩
    (by change 0 < u; omega) (by change u < v - 1; omega)
    (by change v - 1 < v; omega)
  dsimp only [Fin.val_mk] at he
  rw [removePair_add_self, removePair_add_A, removePair_add_B,
    removePair_add_C, removePair_add_D, removePair_add_E] at he
  unfold tropicalCombine
  linarith

/-- The literal integer-indexed ordered flag determinants satisfy every
ordered Plücker/octahedron relation, for all matrix sizes. -/
theorem integerFlag_allOctahedra {n d : Nat}
    (C : Fin d → Nat → Fin n → ℝ) (Q : Nat → ℝ) (z : Fin d) :
    SatisfiesPositiveOctahedra d n (integerFlag C Q z) := by
  intro q hq i j r s hij hjr hrs
  have hnonneg : (0 : Int) ≤ (n : Int) - 2 := by
    rw [← hq.2.2]
    exact Finset.sum_nonneg (fun t _ => hq.1 t)
  obtain ⟨m, hn⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst n
  have hsum : ∑ t : Fin d, pointCounts d q t = m := by
    have hc := counts_sum_cast (d := d) q hq.1
    rw [Fin.sum_univ_eq_sum_range, hq.2.2] at hc
    omega
  have hp := weightedFlagDet_plucker C Q z (pointCounts d q) hsum i j r s hij hjr hrs
  rw [← pointCounts_addPair q hq.1 i r, ← pointCounts_addPair q hq.1 j s,
    ← pointCounts_addPair q hq.1 i j, ← pointCounts_addPair q hq.1 r s,
    ← pointCounts_addPair q hq.1 i s, ← pointCounts_addPair q hq.1 j r] at hp
  exact hp

theorem exponentialFlag_allOctahedra (k n : Nat) (h : IntegerPoint → ℝ) (ε : ℝ) :
    SatisfiesPositiveOctahedra (k + 2) n (exponentialFlag k n h ε) := by
  unfold exponentialFlag concreteFlag
  exact integerFlag_allOctahedra _ _ _

/-- A polynomial octahedron relation of positive functions passes to its
tropical relation whenever all six logarithmic limits exist. -/
theorem positiveOctahedra_limits (d : Nat) (n : Int)
    (X : ℝ → IntegerPoint → ℝ) (h : IntegerPoint → ℝ)
    (hX : ∀ ε, 0 < ε → SatisfiesPositiveOctahedra d n (X ε))
    (hpos : ∀ ε, 0 < ε → ∀ q, OnSimplex d n q → 0 < X ε q)
    (hlim : ∀ q, OnSimplex d n q →
      Tendsto (fun ε => ε * Real.log (X ε q)) (𝓝[>] (0 : ℝ)) (𝓝 (h q))) :
    SatisfiesTropicalOctahedra d n h := by
  intro q hq i j r s hij hjr hrs
  have hv (a b : Fin d) : OnSimplex d n (addPair q a.val b.val) := by
    convert addPair_valid hq a b using 1
    ring
  have hp (a b : Fin d) : ∀ ε, 0 < ε → 0 < X ε (addPair q a.val b.val) :=
    fun ε hε => hpos ε hε _ (hv a b)
  have hl := tropicalize_positiveCombine
    (fun ε => X ε (addPair q i.val j.val)) (fun ε => X ε (addPair q r.val s.val))
    (fun ε => X ε (addPair q i.val s.val)) (fun ε => X ε (addPair q j.val r.val))
    (fun ε => X ε (addPair q j.val s.val))
    _ _ _ _ _ (hp i j) (hp r s) (hp i s) (hp j r) (hp j s)
    (hlim _ (hv i j)) (hlim _ (hv r s)) (hlim _ (hv i s))
    (hlim _ (hv j r)) (hlim _ (hv j s))
  have heq : h (addPair q i.val r.val) =
      tropicalCombine (h (addPair q i.val j.val)) (h (addPair q r.val s.val))
        (h (addPair q i.val s.val)) (h (addPair q j.val r.val))
        (h (addPair q j.val s.val)) := by
    apply tendsto_nhds_unique (hlim _ (hv i r))
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hx := hX ε hε q hq i j r s hij hjr hrs
    have he : X ε (addPair q i.val r.val) =
        positiveCombine (X ε (addPair q i.val j.val)) (X ε (addPair q r.val s.val))
          (X ε (addPair q i.val s.val)) (X ε (addPair q j.val r.val))
          (X ε (addPair q j.val s.val)) :=
      (eq_div_iff (hp j s ε hε).ne').mpr hx
    rw [he]
  rw [heq]
  unfold tropicalCombine
  ring

/-- The extension from arbitrary real fan data satisfies the full
multidimensional octahedron recurrence for EVERY ordered quadruple.
The fan sweep is used only to prove existence of its logarithmic limits. -/
theorem tropicalExtension_allOctahedra {k n : Nat} (hk : 1 ≤ k)
    (h : IntegerPoint → ℝ) :
    SatisfiesTropicalOctahedra (k + 2) n (tropicalExtension k n h) := by
  apply positiveOctahedra_limits (k + 2) n (exponentialFlag k n h)
    (tropicalExtension k n h)
    (fun ε _ => exponentialFlag_allOctahedra k n h ε)
    (fun ε _ q hq => exponentialFlag_positive hk h ε hq)
    (fun q hq => tropicalExtension_limit hk h hq)

/-- The full ordered-octahedron extension is unique for its fan data. -/
theorem tropicalExtension_unique_full {k n : Nat} (hk : 1 ≤ k)
    (h H : IntegerPoint → ℝ)
    (hH : SatisfiesTropicalOctahedra (k + 2) n H)
    (hseed : ∀ q, OnSimplex (k + 2) n q → IsFanSeed q → H q = h q)
    {q : IntegerPoint} (hq : OnSimplex (k + 2) n q) :
    H q = tropicalExtension k n h q :=
  tropicalExtension_unique hk h H (tropicalOctahedra_sweep hH) hseed hq

end FanIdentity.Full
