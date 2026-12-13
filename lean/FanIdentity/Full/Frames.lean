import FanIdentity.Full.SeedIdentification
import Mathlib.LinearAlgebra.Matrix.Diagonal

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators
open Matrix

section Products

variable {R : Type*} [CommRing R] {n : Nat}

/-- The actual ordered product of the transition matrices: `frame A 0 = I`
and `frame A (t+1) = A t * ... * A 0`. Thus paper frame C₁ is index zero. -/
def frame (A : Nat → Matrix (Fin n) (Fin n) R) : Nat → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | t + 1 => A t * frame A t

def UpperTriangular (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ r c, c < r → A r c = 0

theorem upperTriangular_mul (A B : Matrix (Fin n) (Fin n) R)
    (hA : UpperTriangular A) (hB : UpperTriangular B) : UpperTriangular (A * B) := by
  intro r c hcr
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases htr : t < r
  · rw [hA r t htr, zero_mul]
  · rw [hB t c (by omega), mul_zero]

theorem frame_upperTriangular (A : Nat → Matrix (Fin n) (Fin n) R)
    (hA : ∀ t, UpperTriangular (A t)) (t : Nat) : UpperTriangular (frame A t) := by
  induction t with
  | zero =>
    intro r c hcr
    simp [frame, ne_of_gt hcr]
  | succ t ih => exact upperTriangular_mul (A t) (frame A t) (hA t) ih

/-- The leading principal block, with its literal order of indices. -/
def leading (j : Nat) (hj : j ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin j) (Fin j) R := A.submatrix (Fin.castLE hj) (Fin.castLE hj)

theorem leading_one (j : Nat) (hj : j ≤ n) :
    leading j hj (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext r c
  simp [leading, Matrix.one_apply]

theorem leading_mul (j : Nat) (hj : j ≤ n)
    (A C : Matrix (Fin n) (Fin n) R) (hC : UpperTriangular C) :
    leading j hj (A * C) = leading j hj A * leading j hj C := by
  ext r c
  simp only [leading, Matrix.submatrix_apply, Matrix.mul_apply]
  let e : Fin j → Fin n := Fin.castLE hj
  have hz (t : Fin n) (ht : t ∉ Finset.univ.image e) :
      A (e r) t * C t (e c) = 0 := by
    have hlt : j ≤ t.val := by
      by_contra h
      have htj : t.val < j := by omega
      apply ht
      exact Finset.mem_image.mpr ⟨⟨t.val, htj⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hC t (e c) (by change c.val < t.val; omega), mul_zero]
  calc
    _ = ∑ t ∈ Finset.univ.image e, A (e r) t * C t (e c) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => hz t ht)
    _ = _ := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Fin.ext (congrArg (fun x : Fin n => x.val) hab)

/-- Principal minor ratios telescope through the concrete matrix product.
The hypothesis is a scalar evaluation of each transition's principal minor,
not an evaluation of the frame being constructed. -/
theorem frame_principal (A : Nat → Matrix (Fin n) (Fin n) R)
    (hA : ∀ t, UpperTriangular (A t)) (j : Nat) (hj : j ≤ n)
    (Q : Nat → R)
    (hstep : ∀ t, Q t * (leading j hj (A t)).det = Q (t + 1)) (t : Nat) :
    Q 0 * (leading j hj (frame A t)).det = Q t := by
  induction t with
  | zero => simp [frame, leading_one]
  | succ t ih =>
    rw [frame, leading_mul j hj (A t) (frame A t) (frame_upperTriangular A hA t),
      Matrix.det_mul]
    calc
      _ = (leading j hj (A t)).det *
          (Q 0 * (leading j hj (frame A t)).det) := by ring
      _ = (leading j hj (A t)).det * Q t := by rw [ih]
      _ = Q (t + 1) := by rw [mul_comm, hstep]

end Products

section DiagonalGauge

variable {R : Type*} [Field R] {n : Nat}

def diagonalGauge (q : Fin n → R) : Matrix (Fin n) (Fin n) R := Matrix.diagonal q

def inverseDiagonalGauge (q : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i => (q i)⁻¹)

theorem inverseDiagonalGauge_mul (q : Fin n → R) (hq : ∀ i, q i ≠ 0) :
    inverseDiagonalGauge q * diagonalGauge q = 1 := by
  rw [inverseDiagonalGauge, diagonalGauge, Matrix.diagonal_mul_diagonal]
  simp [hq]

theorem diagonalGauge_mul_inverse (q : Fin n → R) (hq : ∀ i, q i ≠ 0) :
    diagonalGauge q * inverseDiagonalGauge q = 1 := by
  rw [inverseDiagonalGauge, diagonalGauge, Matrix.diagonal_mul_diagonal]
  simp [hq]

/-- Gauge each actual path-transfer matrix by the successive edge diagonals. -/
def gaugedTransition (T : Nat → Matrix (Fin n) (Fin n) R)
    (Q : Nat → Fin n → R) (t : Nat) : Matrix (Fin n) (Fin n) R :=
  diagonalGauge (Q (t + 1)) * T t * inverseDiagonalGauge (Q t)

/-- All internal diagonal matrices cancel in the concrete ordered product.
This is the paper's identity Cₜ = Dₜ Kₜ D₁⁻¹, with indices shifted by one. -/
theorem frame_diagonal_gauge (T : Nat → Matrix (Fin n) (Fin n) R)
    (Q : Nat → Fin n → R) (hQ : ∀ t i, Q t i ≠ 0) (t : Nat) :
    frame (gaugedTransition T Q) t =
      diagonalGauge (Q t) * frame T t * inverseDiagonalGauge (Q 0) := by
  induction t with
  | zero => simp [frame, diagonalGauge_mul_inverse _ (hQ 0)]
  | succ t ih =>
    rw [frame, frame, gaugedTransition, ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inverseDiagonalGauge (Q t)) (diagonalGauge (Q t)),
      inverseDiagonalGauge_mul _ (hQ t), Matrix.one_mul]

theorem gaugedTransition_apply (T : Nat → Matrix (Fin n) (Fin n) R)
    (Q : Nat → Fin n → R) (t : Nat) (i j : Fin n) :
    gaugedTransition T Q t i j = Q (t + 1) i * T t i j * (Q t j)⁻¹ := by
  simp [gaugedTransition, diagonalGauge, inverseDiagonalGauge,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem frame_diagonal_gauge_apply (T : Nat → Matrix (Fin n) (Fin n) R)
    (Q : Nat → Fin n → R) (hQ : ∀ t i, Q t i ≠ 0)
    (t : Nat) (i j : Fin n) :
    frame (gaugedTransition T Q) t i j = Q t i * frame T t i j * (Q 0 j)⁻¹ := by
  rw [frame_diagonal_gauge T Q hQ t]
  simp [diagonalGauge, inverseDiagonalGauge, Matrix.mul_diagonal, Matrix.diagonal_mul]

end DiagonalGauge

end FanIdentity.Full.FlagDeterminants
