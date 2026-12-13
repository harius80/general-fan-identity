import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.SplitIfs

/-! Concrete support-span induction for the solved octahedron sweep. -/

namespace FanIdentity.Full
open scoped BigOperators

abbrev IntegerPoint := Nat → Int

def pointMove (q : IntegerPoint) (a b : Nat) : IntegerPoint :=
  fun i => q i - (if i = a then 1 else 0) + (if i = b then 1 else 0)

def OnSimplex (d : Nat) (n : Int) (q : IntegerPoint) : Prop :=
  (∀ i, 0 ≤ q i) ∧ (∀ i, d ≤ i → q i = 0) ∧
    (∑ i ∈ Finset.range d, q i) = n

def SupportedBetween (q : IntegerPoint) (u v : Nat) : Prop :=
  ∀ i, i ≠ 0 → (i < u ∨ v < i) → q i = 0

def IsFanSeed (q : IntegerPoint) : Prop :=
  ∃ u v, v ≤ u + 1 ∧ SupportedBetween q u v

theorem pointMove_valid {d : Nat} {n : Int} {q : IntegerPoint}
    (hq : OnSimplex d n q) {a b : Nat} (ha : a < d) (hb : b < d)
    (hqa : 0 < q a) : OnSimplex d n (pointMove q a b) := by
  rcases hq with ⟨hnonneg, hbounded, hsum⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := hnonneg i
    simp only [pointMove]
    split_ifs <;> subst_vars <;> omega
  · intro i hi
    have hia : i ≠ a := by omega
    have hib : i ≠ b := by omega
    simp [pointMove, hia, hib, hbounded i hi]
  · simp only [pointMove, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [Finset.mem_range, ha, hb, hsum]

theorem pointMove_supported {q : IntegerPoint} {u v a b : Nat}
    (hq : SupportedBetween q u v) (ha : u ≤ a) (hav : a ≤ v)
    (hb : b = 0 ∨ (u ≤ b ∧ b ≤ v)) :
    SupportedBetween (pointMove q a b) u v := by
  intro i hi hout
  have hia : i ≠ a := by omega
  have hib : i ≠ b := by rcases hb with hb | hb <;> omega
  simp [pointMove, hia, hib, hq i hi hout]

theorem supported_shrink_left {q : IntegerPoint} {u v : Nat}
    (hs : SupportedBetween q u v) (hu : q u = 0) :
    SupportedBetween q (u + 1) v := by
  intro i hi hout
  by_cases h : i = u
  · simpa [h] using hu
  · apply hs i hi
    omega

theorem supported_shrink_right {q : IntegerPoint} {u v : Nat}
    (hs : SupportedBetween q u v) (hv : q v = 0) :
    SupportedBetween q u (v - 1) := by
  intro i hi hout
  by_cases h : i = v
  · simpa [h] using hv
  · apply hs i hi
    omega

def EndpointMass (q : IntegerPoint) (u v : Nat) : Nat :=
  (q u + q v).toNat

theorem pointMove_mass_left {q : IntegerPoint} {u v b : Nat}
    (hu : 0 < q u) (hv : 0 ≤ q v) (huv : u < v)
    (hbu : b ≠ u) (hbv : b ≠ v) :
    EndpointMass (pointMove q u b) u v < EndpointMass q u v := by
  have huv' : u ≠ v := by omega
  have hvu : v ≠ u := by omega
  have hub : u ≠ b := Ne.symm hbu
  have hvb : v ≠ b := Ne.symm hbv
  simp [EndpointMass, pointMove, hvu, hub, hvb]
  omega

theorem pointMove_mass_right {q : IntegerPoint} {u v b : Nat}
    (hu : 0 ≤ q u) (hv : 0 < q v) (huv : u < v)
    (hbu : b ≠ u) (hbv : b ≠ v) :
    EndpointMass (pointMove q v b) u v < EndpointMass q u v := by
  have huv' : u ≠ v := by omega
  have hvu : v ≠ u := by omega
  have hub : u ≠ b := Ne.symm hbu
  have hvb : v ≠ b := Ne.symm hbv
  simp [EndpointMass, pointMove, huv', hub, hvb]
  omega

variable {R : Type*}

/-- The five arguments are the four numerator sites followed by the old site.
The usual positive and tropical operations are special cases of `combine`. -/
def SatisfiesFanSweep (d : Nat) (n : Int)
    (combine : R → R → R → R → R → R) (H : IntegerPoint → R) : Prop :=
  ∀ q, OnSimplex d n q → ∀ u v,
    1 ≤ u → u + 1 < v → v < d → 0 < q u → 0 < q v →
    H q = combine
      (H (pointMove q v 0))
      (H (pointMove q u (v - 1)))
      (H (pointMove q u 0))
      (H (pointMove q v (v - 1)))
      (H (pointMove (pointMove q u 0) v (v - 1)))

/-- Structural induction over the concrete five-child fan sweep.
The induction decreases support span, then the mass at its two endpoints. -/
theorem fanSweep_induction (d : Nat) (n : Int) (P : IntegerPoint → Prop)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q → P q)
    (hstep : ∀ q, OnSimplex d n q → ∀ u v,
      1 ≤ u → u + 1 < v → v < d → 0 < q u → 0 < q v →
      P (pointMove q v 0) → P (pointMove q u (v - 1)) →
      P (pointMove q u 0) → P (pointMove q v (v - 1)) →
      P (pointMove (pointMove q u 0) v (v - 1)) → P q)
    {q : IntegerPoint} (hq : OnSimplex d n q) : P q := by
  have interval : ∀ L u v, 1 ≤ u → v < d → v - u = L →
      ∀ q, OnSimplex d n q → SupportedBetween q u v → P q := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ihL =>
      intro u v hu hv hL
      have withMass : ∀ M q, OnSimplex d n q → SupportedBetween q u v →
          EndpointMass q u v = M → P q := by
        intro M
        induction M using Nat.strong_induction_on with
        | h M ihM =>
          intro q hq hs hM
          by_cases hsmall : v ≤ u + 1
          · exact hseed q hq ⟨u, v, hsmall, hs⟩
          have huv : u + 1 < v := by omega
          by_cases hzeroU : q u = 0
          · exact ihL (v - (u + 1)) (by omega) (u + 1) v
              (by omega) hv rfl q hq (supported_shrink_left hs hzeroU)
          by_cases hzeroV : q v = 0
          · exact ihL (v - 1 - u) (by omega) u (v - 1)
              hu (by omega) rfl q hq (supported_shrink_right hs hzeroV)
          have hqu : 0 < q u := by have := hq.1 u; omega
          have hqv : 0 < q v := by have := hq.1 v; omega
          have huD : u < d := by omega
          have hzeroD : 0 < d := by omega
          have hprevD : v - 1 < d := by omega
          have child (r : IntegerPoint) (hr : OnSimplex d n r)
              (hsr : SupportedBetween r u v)
              (hmr : EndpointMass r u v < EndpointMass q u v) : P r :=
            ihM (EndpointMass r u v) (by omega) r hr hsr rfl
          have hA := child (pointMove q v 0)
            (pointMove_valid hq hv hzeroD hqv)
            (pointMove_supported hs (by omega) (by omega) (Or.inl rfl))
            (pointMove_mass_right (hq.1 u) hqv (by omega) (by omega) (by omega))
          have hB := child (pointMove q u (v - 1))
            (pointMove_valid hq huD hprevD hqu)
            (pointMove_supported hs (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))
            (pointMove_mass_left hqu (hq.1 v) (by omega) (by omega) (by omega))
          have hCvalid := pointMove_valid hq huD hzeroD hqu
          have hCsupp := pointMove_supported hs (by omega : u ≤ u)
            (by omega : u ≤ v) (Or.inl rfl : 0 = 0 ∨ (u ≤ 0 ∧ 0 ≤ v))
          have hCmass := pointMove_mass_left hqu (hq.1 v) (by omega : u < v)
            (by omega : 0 ≠ u) (by omega : 0 ≠ v)
          have hC := child (pointMove q u 0) hCvalid hCsupp hCmass
          have hD := child (pointMove q v (v - 1))
            (pointMove_valid hq hv hprevD hqv)
            (pointMove_supported hs (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))
            (pointMove_mass_right (hq.1 u) hqv (by omega) (by omega) (by omega))
          have hCv : 0 < pointMove q u 0 v := by
            have hvu : v ≠ u := by omega
            have hv0 : v ≠ 0 := by omega
            simpa [pointMove, hvu, hv0] using hqv
          have hE := child (pointMove (pointMove q u 0) v (v - 1))
            (pointMove_valid hCvalid hv hprevD hCv)
            (pointMove_supported hCsupp (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))
            (Nat.lt_trans (pointMove_mass_right (hCvalid.1 u) hCv
              (by omega) (by omega) (by omega)) hCmass)
          exact hstep q hq u v hu huv hv hqu hqv hA hB hC hD hE
      intro q hq hs
      exact withMass (EndpointMass q u v) q hq hs rfl
  by_cases hd : d ≤ 2
  · apply hseed q hq
    refine ⟨1, 1, by omega, ?_⟩
    intro i hi hout
    apply hq.2.1 i
    omega
  · apply interval (d - 1 - 1) 1 (d - 1) (by omega) (by omega) rfl q hq
    intro i hi hout
    apply hq.2.1 i
    omega

/-- Two solutions of the solved sweep agreeing on the fan agree everywhere. -/
theorem fanSweep_unique (d : Nat) (n : Int)
    (combine : R → R → R → R → R → R) (H K : IntegerPoint → R)
    (hH : SatisfiesFanSweep d n combine H)
    (hK : SatisfiesFanSweep d n combine K)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q → H q = K q)
    {q : IntegerPoint} (hq : OnSimplex d n q) : H q = K q := by
  apply fanSweep_induction d n (fun q ↦ H q = K q) hseed ?_ hq
  intro q hq u v hu huv hv hqu hqv hA hB hC hD hE
  rw [hH q hq u v hu huv hv hqu hqv,
    hK q hq u v hu huv hv hqu hqv, hA, hB, hC, hD, hE]

end FanIdentity.Full
