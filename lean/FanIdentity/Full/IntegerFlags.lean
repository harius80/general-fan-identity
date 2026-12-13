import FanIdentity.Full.FlagDeterminants
import FanIdentity.Full.PositiveSweep
import Mathlib.Tactic.Ring

namespace FanIdentity.Full

open scoped BigOperators
open FlagDeterminants

/-- Concrete finite nonnegative prefix counts extracted from an integer site. -/
def pointCounts (d : Nat) (q : IntegerPoint) : Fin d → Nat :=
  fun t => (q t.val).toNat

def removePair (q : IntegerPoint) (u v : Nat) : IntegerPoint :=
  fun t => q t - (if t = u then 1 else 0) - (if t = v then 1 else 0)

def addPair (q : IntegerPoint) (a b : Nat) : IntegerPoint :=
  fun t => q t + (if t = a then 1 else 0) + (if t = b then 1 else 0)

theorem pointCounts_addPair {d : Nat} (q : IntegerPoint)
    (hnonneg : ∀ t, 0 ≤ q t) (a b : Fin d) :
    pointCounts d (addPair q a.val b.val) =
      increment (increment (pointCounts d q) b) a := by
  funext t
  have ht := hnonneg t.val
  simp only [pointCounts, addPair, increment_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem removePair_nonnegative (q : IntegerPoint) (hnonneg : ∀ t, 0 ≤ q t)
    (u v : Nat) (huv : u ≠ v) (hu : 0 < q u) (hv : 0 < q v) :
    ∀ t, 0 ≤ removePair q u v t := by
  intro t
  have ht := hnonneg t
  simp only [removePair]
  split_ifs <;> subst_vars <;> omega

theorem counts_sum_cast {d : Nat} (q : IntegerPoint) (hnonneg : ∀ t, 0 ≤ q t) :
    ((∑ t : Fin d, pointCounts d q t : Nat) : Int) =
      ∑ t : Fin d, q t.val := by
  simp only [Nat.cast_sum, pointCounts, Int.toNat_of_nonneg (hnonneg _)]

theorem removePair_sum {d : Nat} {n : Int} {q : IntegerPoint}
    (hq : OnSimplex d n q) (u v : Nat) (hu : u < d) (hv : v < d) :
    (∑ t : Fin d, removePair q u v t.val) = n - 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  simp only [removePair, Finset.sum_sub_distrib]
  simp [Finset.mem_range, hu, hv, hq.2.2]
  ring

theorem removePair_add_self (q : IntegerPoint) (u v : Nat) :
    addPair (removePair q u v) u v = q := by
  funext t
  simp only [addPair, removePair]
  ring

theorem removePair_add_A (q : IntegerPoint) (u v : Nat) :
    addPair (removePair q u v) 0 u = pointMove q v 0 := by
  funext t
  simp only [addPair, removePair, pointMove]
  ring

theorem removePair_add_B (q : IntegerPoint) (u v : Nat) :
    addPair (removePair q u v) (v - 1) v = pointMove q u (v - 1) := by
  funext t
  simp only [addPair, removePair, pointMove]
  ring

theorem removePair_add_C (q : IntegerPoint) (u v : Nat) :
    addPair (removePair q u v) 0 v = pointMove q u 0 := by
  funext t
  simp only [addPair, removePair, pointMove]
  ring

theorem removePair_add_D (q : IntegerPoint) (u v : Nat) :
    addPair (removePair q u v) u (v - 1) = pointMove q v (v - 1) := by
  funext t
  simp only [addPair, removePair, pointMove]
  ring

theorem removePair_add_E (q : IntegerPoint) (u v : Nat) :
    addPair (removePair q u v) 0 (v - 1) = pointMove (pointMove q u 0) v (v - 1) := by
  funext t
  simp only [addPair, removePair, pointMove]
  ring

/-- The actual ordered flag determinant evaluated at an integer simplex site.
The arbitrary scalar `Q` depends only on the selected coordinate `z`. -/
noncomputable def integerFlag {n d : Nat} (C : Fin d → Nat → Fin n → ℝ)
    (Q : Nat → ℝ) (z : Fin d) (q : IntegerPoint) : ℝ :=
  weightedFlagDet C Q z (pointCounts d q)

/-- The concrete ordered flag determinant satisfies every polynomial relation
used by the full fan sweep. Positivity of its values is not assumed. -/
theorem integerFlag_positiveFanRelations {m d : Nat}
    (C : Fin d → Nat → Fin (m + 2) → ℝ) (Q : Nat → ℝ) (z : Fin d) :
    SatisfiesPositiveFanRelations d (m + 2) (integerFlag C Q z) := by
  intro q hq u v hu huv hv hqu hqv
  have hzero : 0 < d := by omega
  have huD : u < d := by omega
  have hprev : v - 1 < d := by omega
  let L := removePair q u v
  have hL : ∀ t, 0 ≤ L t :=
    removePair_nonnegative q hq.1 u v (by omega) hqu hqv
  have hsum : ∑ t : Fin d, pointCounts d L t = m := by
    have hs := removePair_sum hq u v huD hv
    have hc := counts_sum_cast (d := d) L hL
    change ((∑ t : Fin d, pointCounts d L t : Nat) : Int) =
      ∑ t : Fin d, removePair q u v t.val at hc
    omega
  let i0 : Fin d := ⟨0, hzero⟩
  let iu : Fin d := ⟨u, huD⟩
  let ip : Fin d := ⟨v - 1, hprev⟩
  let iv : Fin d := ⟨v, hv⟩
  have hp := weightedFlagDet_plucker C Q z (pointCounts d L) hsum i0 iu ip iv
    (by change 0 < u; omega) (by change u < v - 1; omega)
    (by change v - 1 < v; omega)
  rw [← pointCounts_addPair L hL i0 ip, ← pointCounts_addPair L hL iu iv,
    ← pointCounts_addPair L hL i0 iu, ← pointCounts_addPair L hL ip iv,
    ← pointCounts_addPair L hL i0 iv, ← pointCounts_addPair L hL iu ip] at hp
  change integerFlag C Q z (addPair (removePair q u v) 0 (v - 1)) *
      integerFlag C Q z (addPair (removePair q u v) u v) =
    integerFlag C Q z (addPair (removePair q u v) 0 u) *
      integerFlag C Q z (addPair (removePair q u v) (v - 1) v) +
    integerFlag C Q z (addPair (removePair q u v) 0 v) *
      integerFlag C Q z (addPair (removePair q u v) u (v - 1)) at hp
  rw [removePair_add_self, removePair_add_A, removePair_add_B,
    removePair_add_C, removePair_add_D, removePair_add_E] at hp
  simpa only [mul_comm] using hp

/-- The same recurrence theorem for every matrix size. At sizes zero and one
the sweep has no admissible update, as follows from nonnegativity and mass. -/
theorem integerFlag_positiveFanRelations_all_sizes {n d : Nat}
    (C : Fin d → Nat → Fin n → ℝ) (Q : Nat → ℝ) (z : Fin d) :
    SatisfiesPositiveFanRelations d (n : Int) (integerFlag C Q z) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simpa only [Nat.cast_add, Nat.cast_ofNat] using integerFlag_positiveFanRelations C Q z
  · intro q hq u v hu huv hv hqu hqv
    have hL := removePair_nonnegative q hq.1 u v (by omega) hqu hqv
    have hs := removePair_sum hq u v (by omega) hv
    have hnonneg : 0 ≤ ∑ t : Fin d, removePair q u v t.val :=
      Finset.sum_nonneg (fun t _ => hL t.val)
    omega

/-- Seed positivity now implies positivity of every concrete flag determinant
in the simplex; no positivity of nonseed determinants is assumed. -/
theorem integerFlag_positive {n d : Nat}
    (C : Fin d → Nat → Fin n → ℝ) (Q : Nat → ℝ) (z : Fin d)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q → 0 < integerFlag C Q z q)
    {q : IntegerPoint} (hq : OnSimplex d n q) :
    0 < integerFlag C Q z q :=
  positiveFanRelations_positive d n (integerFlag C Q z)
    (integerFlag_positiveFanRelations_all_sizes C Q z) hseed hq

/-- Consequently these concrete determinants are the unique positive sweep
with their specified fan data. -/
theorem integerFlag_unique {n d : Nat}
    (C : Fin d → Nat → Fin n → ℝ) (Q : Nat → ℝ) (z : Fin d)
    (Y : IntegerPoint → ℝ) (hY : SatisfiesPositiveFanRelations d n Y)
    (hpos : ∀ q, OnSimplex d n q → IsFanSeed q → 0 < integerFlag C Q z q)
    (hseed : ∀ q, OnSimplex d n q → IsFanSeed q → integerFlag C Q z q = Y q)
    {q : IntegerPoint} (hq : OnSimplex d n q) : integerFlag C Q z q = Y q :=
  positiveFanRelations_unique d n (integerFlag C Q z) Y
    (integerFlag_positiveFanRelations_all_sizes C Q z) hY hpos hseed hq

end FanIdentity.Full
