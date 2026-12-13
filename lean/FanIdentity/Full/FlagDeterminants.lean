import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import FanIdentity.Full.RowStacks

/-!
# Stacked flag determinants and their octahedron relation

The shared-row Plücker identity below is proved over an arbitrary commutative
ring, including singular matrices. Its proof uses the unconditional adjugate
form of Cramer's rule, with no independence or determinant identities assumed.
-/

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators
open Matrix

section SharedRows

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Replace the two distinguished rows by the displayed ordered pair.
All other rows remain exactly those of `M`. -/
def rowBracket (M : Matrix I I R) (i j : I) (a b : I → R) : R :=
  ((M.updateRow j b).updateRow i a).det

/-- The division-free row form of Cramer's rule. -/
theorem row_cramer_expansion (A : Matrix I I R) (b : I → R) :
    (∑ l, Matrix.cramer Aᵀ b l • A l) = A.det • b := by
  simpa only [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum, Matrix.det_transpose]
    using Matrix.mulVec_cramer Aᵀ b

/-- Arbitrary-size Plücker with the other rows held fixed. No nonsingularity
assumption is needed, and the ring may have zero divisors. -/
theorem shared_rows_plucker (M : Matrix I I R) (i j : I) (hij : i ≠ j)
    (a b c d : I → R) :
    rowBracket M i j a c * rowBracket M i j b d =
      rowBracket M i j a b * rowBracket M i j c d +
        rowBracket M i j a d * rowBracket M i j b c := by
  let A := (M.updateRow j c).updateRow i a
  let B := M.updateRow j d
  let f : (I → R) →ₗ[R] R := (LinearMap.proj i).comp (Matrix.cramer Bᵀ)
  have hf (v : I → R) : f v = (B.updateRow i v).det :=
    Matrix.cramer_transpose_apply B v i
  have hzero (l : I) (hli : l ≠ i) (hlj : l ≠ j) : f (A l) = 0 := by
    rw [hf]
    have hrow : A l = B l := by simp [A, B, hli, hlj]
    rw [hrow]
    exact Matrix.det_updateRow_eq_zero hli
  have h := congrArg f (row_cramer_expansion A b)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  have hsum : (∑ l, Matrix.cramer Aᵀ b l * f (A l)) =
      Matrix.cramer Aᵀ b i * f (A i) + Matrix.cramer Aᵀ b j * f (A j) := by
    calc
      _ = ∑ l ∈ ({i, j} : Finset I), Matrix.cramer Aᵀ b l * f (A l) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl
        have hli : l ≠ i := fun hli => hl (by simp [hli])
        have hlj : l ≠ j := fun hlj => hl (by simp [hlj])
        rw [hzero l hli hlj, mul_zero]
      _ = _ := by simp [hij]
  rw [hsum] at h
  have hai : A i = a := by simp [A]
  have haj : A j = c := by simp [A, hij.symm]
  have hci : Matrix.cramer Aᵀ b i = rowBracket M i j b c := by
    simp only [Matrix.cramer_transpose_apply, A, rowBracket, Matrix.updateRow_idem]
  have hcj : Matrix.cramer Aᵀ b j = rowBracket M i j a b := by
    rw [Matrix.cramer_transpose_apply]
    simp only [A, rowBracket, Matrix.updateRow_comm _ hij, Matrix.updateRow_idem]
  rw [hai, haj, hci, hcj, hf, hf, hf] at h
  change rowBracket M i j b c * rowBracket M i j a d +
    rowBracket M i j a b * rowBracket M i j c d =
      rowBracket M i j a c * rowBracket M i j b d at h
  grind

end SharedRows

section OrderedStacks

variable {R : Type*} [CommRing R]

/-- The actual square matrix of ordered prefix rows. The zero default is never
used when the prefix lengths sum to the column dimension. -/
def stackMatrix {n d : Nat} (C : Fin d → Nat → Fin n → R)
    (q : Fin d → Nat) : Matrix (Fin n) (Fin n) R :=
  fun i => (stackRows C q).getD i.val 0

/-- The determinant of the literal ordered prefix stack. -/
def flagDet {n d : Nat} (C : Fin d → Nat → Fin n → R) (q : Fin d → Nat) : R :=
  (stackMatrix C q).det

/-- Convert a row list of known length to its exact finite tuple. -/
def listTuple {V : Type*} {n : Nat} (L : List V) (h : L.length = n) : Fin n → V :=
  fun i => L.get ⟨i.val, by omega⟩

theorem ofFn_listTuple {V : Type*} {n : Nat} (L : List V) (h : L.length = n) :
    List.ofFn (listTuple L h) = L := by
  subst n
  exact List.ofFn_get L

/-- Two distinguished rows followed by a fixed common row tuple. -/
def prependTwo {m : Nat} (U : Fin m → Fin (m + 2) → R)
    (a b : Fin (m + 2) → R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.vecCons a (Matrix.vecCons b U)

theorem rowBracket_prependTwo {m : Nat} (U : Fin m → Fin (m + 2) → R)
    (a b : Fin (m + 2) → R) :
    rowBracket (prependTwo U 0 0) 0 1 a b = (prependTwo U a b).det := by
  unfold rowBracket
  congr 1
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [prependTwo]
  · refine Fin.cases ?_ (fun i'' => ?_) i'
    · simp [prependTwo]
    · simp [prependTwo, Matrix.updateRow_apply, Fin.succ_ne_zero,
        show i''.succ.succ ≠ (1 : Fin (m + 2)) by
          intro h
          have hh := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_one] at hh
          omega]

theorem prependTwo_plucker {m : Nat} (U : Fin m → Fin (m + 2) → R)
    (a b c d : Fin (m + 2) → R) :
    (prependTwo U a c).det * (prependTwo U b d).det =
      (prependTwo U a b).det * (prependTwo U c d).det +
        (prependTwo U a d).det * (prependTwo U b c).det := by
  simpa only [rowBracket_prependTwo] using
    shared_rows_plucker (prependTwo U 0 0) 0 1 Fin.zero_ne_one a b c d

/-- Each insertion contributes its parity sign. Both positions are positions
in the common-row list, so their product splits into one factor per frame. -/
theorem det_two_insertions {m : Nat} (U : Fin m → Fin (m + 2) → R)
    (pa : Fin (m + 2)) (pb : Fin (m + 1)) (a b : Fin (m + 2) → R) :
    Matrix.det (pa.insertNth a (pb.insertNth b U)) =
      ((-1 : R) ^ pa.val * (-1 : R) ^ pb.val) * (prependTwo U a b).det := by
  have h₁ := (Matrix.detRowAlternating :
    (Fin (m + 2) → R) [⋀^Fin (m + 2)]→ₗ[R] R).map_insertNth
      pa a (pb.insertNth b U)
  have h₂ := ((Matrix.detRowAlternating :
    (Fin (m + 2) → R) [⋀^Fin (m + 2)]→ₗ[R] R).curryLeft a).map_insertNth pb b U
  change Matrix.det (pa.insertNth a (pb.insertNth b U)) =
    (-1 : ℤ) ^ pa.val • Matrix.det (Matrix.vecCons a (pb.insertNth b U)) at h₁
  change Matrix.det (Matrix.vecCons a (pb.insertNth b U)) =
    (-1 : ℤ) ^ pb.val • (prependTwo U a b).det at h₂
  rw [h₁, h₂]
  simp [prependTwo, zsmul_eq_mul, mul_assoc]

theorem stackMatrix_pair {m d : Nat} (C : Fin d → Nat → Fin (m + 2) → R)
    (q : Fin d → Nat) (hq : ∑ t, q t = m) (a b : Fin d) (hab : a < b) :
    stackMatrix C (increment (increment q b) a) =
      (⟨prefixEnd q a, by have := prefixEnd_le_sum q a; omega⟩ : Fin (m + 2)).insertNth
        (C a (q a))
        ((⟨prefixEnd q b, by have := prefixEnd_le_sum q b; omega⟩ : Fin (m + 1)).insertNth
          (C b (q b)) (listTuple (stackRows C q) ((stackRows_length C q).trans hq))) := by
  let U := listTuple (stackRows C q) ((stackRows_length C q).trans hq)
  have hl : List.ofFn U = stackRows C q := ofFn_listTuple _ _
  have hins : stackRows C (increment (increment q b) a) =
      ((stackRows C q).insertIdx (prefixEnd q b) (C b (q b))).insertIdx
        (prefixEnd q a) (C a (q a)) := by
    rw [stackRows_increment, prefixEnd_increment_later q a b hab, stackRows_increment]
    simp [increment, ne_of_lt hab]
  have he := congrArg (fun L : List (Fin (m + 2) → R) =>
      fun i : Fin (m + 2) => L.getD i.val 0)
    (show List.ofFn ((⟨prefixEnd q a, by have := prefixEnd_le_sum q a; omega⟩ :
          Fin (m + 2)).insertNth (C a (q a))
        ((⟨prefixEnd q b, by have := prefixEnd_le_sum q b; omega⟩ :
          Fin (m + 1)).insertNth (C b (q b)) U)) =
      stackRows C (increment (increment q b) a) by
      rw [ofFn_insertNth, ofFn_insertNth, hl, hins])
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
    Option.getD_some] at he
  exact he.symm

/-- The sign of a pair of inserted frame rows factors as one sign per frame. -/
theorem flagDet_pair {m d : Nat} (C : Fin d → Nat → Fin (m + 2) → R)
    (q : Fin d → Nat) (hq : ∑ t, q t = m) (a b : Fin d) (hab : a < b) :
    flagDet C (increment (increment q b) a) =
      ((-1 : R) ^ prefixEnd q a * (-1 : R) ^ prefixEnd q b) *
        (prependTwo (listTuple (stackRows C q) ((stackRows_length C q).trans hq))
          (C a (q a)) (C b (q b))).det := by
  unfold flagDet
  rw [stackMatrix_pair C q hq a b hab, det_two_insertions]

/-- The full octahedron relation for ordered stacked prefix determinants.
`q` is the common prefix count of total size `m`; each determinant has size
`m+2`. The four frame indices are in their actual increasing order. -/
theorem flagDet_plucker {m d : Nat} (C : Fin d → Nat → Fin (m + 2) → R)
    (q : Fin d → Nat) (hq : ∑ t, q t = m) (i j r s : Fin d)
    (hij : i < j) (hjr : j < r) (hrs : r < s) :
    flagDet C (increment (increment q r) i) * flagDet C (increment (increment q s) j) =
      flagDet C (increment (increment q j) i) * flagDet C (increment (increment q s) r) +
        flagDet C (increment (increment q s) i) * flagDet C (increment (increment q r) j) := by
  rw [flagDet_pair C q hq i r (lt_trans hij hjr),
    flagDet_pair C q hq j s (lt_trans hjr hrs),
    flagDet_pair C q hq i j hij, flagDet_pair C q hq r s hrs,
    flagDet_pair C q hq i s (lt_trans (lt_trans hij hjr) hrs),
    flagDet_pair C q hq j r hjr]
  have h := prependTwo_plucker
    (listTuple (stackRows C q) ((stackRows_length C q).trans hq))
    (C i (q i)) (C j (q j)) (C r (q r)) (C s (q s))
  grind

/-- An arbitrary factor depending on one selected prefix count. The paper's
factor is obtained by taking `Q u = Q₁(n-u)` and the selected coordinate 0. -/
def weightedFlagDet {n d : Nat} (C : Fin d → Nat → Fin n → R)
    (Q : Nat → R) (z : Fin d) (q : Fin d → Nat) : R :=
  Q (q z) * flagDet C q

/-- Multiplying ordered flag determinants by an arbitrary function of a
single coordinate preserves every octahedron relation. -/
theorem weightedFlagDet_plucker {m d : Nat}
    (C : Fin d → Nat → Fin (m + 2) → R) (Q : Nat → R) (z : Fin d)
    (q : Fin d → Nat) (hq : ∑ t, q t = m) (i j r s : Fin d)
    (hij : i < j) (hjr : j < r) (hrs : r < s) :
    weightedFlagDet C Q z (increment (increment q r) i) *
        weightedFlagDet C Q z (increment (increment q s) j) =
      weightedFlagDet C Q z (increment (increment q j) i) *
        weightedFlagDet C Q z (increment (increment q s) r) +
      weightedFlagDet C Q z (increment (increment q s) i) *
        weightedFlagDet C Q z (increment (increment q r) j) := by
  have hir : i < r := lt_trans hij hjr
  have hjs : j < s := lt_trans hjr hrs
  have his : i < s := lt_trans hir hrs
  have hp := flagDet_plucker C q hq i j r s hij hjr hrs
  unfold weightedFlagDet
  by_cases hzi : z = i
  · subst z
    simp only [increment_apply, ne_of_lt hij, ne_of_lt hir, ne_of_lt his, ↓reduceIte]
    grind
  by_cases hzj : z = j
  · subst z
    simp only [increment_apply, ne_of_gt hij, ne_of_lt hjr, ne_of_lt hjs, ↓reduceIte]
    grind
  by_cases hzr : z = r
  · subst z
    simp only [increment_apply, ne_of_gt hir, ne_of_gt hjr, ne_of_lt hrs, ↓reduceIte]
    grind
  by_cases hzs : z = s
  · subst z
    simp only [increment_apply, ne_of_gt his, ne_of_gt hjs, ne_of_gt hrs, ↓reduceIte]
    grind
  · simp only [increment_apply, hzi, hzj, hzr, hzs, ↓reduceIte]
    grind

end OrderedStacks

end FanIdentity.Full.FlagDeterminants
