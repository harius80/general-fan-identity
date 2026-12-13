import FanIdentity.Full.SignedFlagReduction
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators
open Matrix

variable {R : Type*} [CommRing R]

/-- The first `l` rows of the old frame followed by the first `r` rows
of the next frame, in the paper's prescribed row order. -/
def twoFrameMatrix {l r : Nat}
    (C D : Matrix (Fin (l + r)) (Fin (l + r)) R) :
    Matrix (Fin (l + r)) (Fin (l + r)) R :=
  Fin.append (fun i : Fin l => C (Fin.castAdd r i))
    (fun i : Fin r => D ⟨i.val, by omega⟩)

/-- The contiguous top-right chamber minor used by the fan seed. -/
def chamberMatrix {l r : Nat} (A : Matrix (Fin (l + r)) (Fin (l + r)) R) :
    Matrix (Fin r) (Fin r) R :=
  fun i j => A ⟨i.val, by omega⟩ (Fin.natAdd l j)

theorem twoFrameMatrix_factor {l r : Nat}
    (A C : Matrix (Fin (l + r)) (Fin (l + r)) R) :
    twoFrameMatrix C (A * C) = twoFrameMatrix 1 A * C := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [twoFrameMatrix, Fin.append_left, Matrix.mul_apply]
    simp [Matrix.one_apply]
  · simp only [twoFrameMatrix, Fin.append_right, Matrix.mul_apply]

theorem twoFrameMatrix_identity_det {l r : Nat}
    (A : Matrix (Fin (l + r)) (Fin (l + r)) R) :
    (twoFrameMatrix 1 A).det = (chamberMatrix A).det := by
  have hm : (twoFrameMatrix 1 A).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 : Matrix (Fin l) (Fin l) R) 0
        (fun (i : Fin r) (j : Fin l) => A ⟨i.val, by omega⟩ (Fin.castAdd r j))
        (chamberMatrix A) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [twoFrameMatrix, Matrix.one_apply]
      | inr j =>
        have hij : Fin.castAdd r i ≠ Fin.natAdd l j := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        simp [twoFrameMatrix, hij]
    | inr i =>
      cases j <;> simp [twoFrameMatrix, chamberMatrix]
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul] using hd

/-- Concrete fan seed determinant factorization. It holds even for singular
frames, and identifies the exact contiguous chamber minor. -/
theorem twoFrameMatrix_det {l r : Nat}
    (A C : Matrix (Fin (l + r)) (Fin (l + r)) R) :
    (twoFrameMatrix C (A * C)).det = C.det * (chamberMatrix A).det := by
  rw [twoFrameMatrix_factor, Matrix.det_mul, twoFrameMatrix_identity_det, mul_comm]

/-- Leading principal blocks commute with multiplication when the right
factor is upper triangular. This is the actual truncation needed after C₀. -/
theorem prefix_product {j u : Nat}
    (A C : Matrix (Fin (j + u)) (Fin (j + u)) R)
    (hupper : ∀ r c, c < r → C r c = 0) :
    (A * C).submatrix (Fin.castAdd u) (Fin.castAdd u) =
      A.submatrix (Fin.castAdd u) (Fin.castAdd u) *
        C.submatrix (Fin.castAdd u) (Fin.castAdd u) := by
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have hz : ∀ t : Fin u, C (Fin.natAdd j t) (Fin.castAdd u c) = 0 := by
    intro t
    apply hupper
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

/-- A seed supported on two ordered frames is their prefix concatenation. -/
theorem stackMatrix_two {l r d : Nat}
    (C : Fin d → Nat → Fin (l + r) → R) (a b : Fin d) (hab : a < b) :
    stackMatrix C (fun t => if t = a then l else if t = b then r else 0) =
      Fin.append (fun s : Fin l => C a s.val) (fun s : Fin r => C b s.val) := by
  ext i j
  unfold stackMatrix
  rw [stackRows_two C a b hab, ← List.ofFn_fin_append]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
    ↓reduceDIte, Option.getD_some]

/-- Literal stacked-frame seed identification from the relation between two
consecutive frames. The prefix equalities below select actual matrix rows. -/
theorem flagDet_two_frame {l r d : Nat}
    (F : Fin d → Nat → Fin (l + r) → R) (a b : Fin d) (hab : a < b)
    (A C : Matrix (Fin (l + r)) (Fin (l + r)) R)
    (hfirst : ∀ s : Fin l, F a s.val = C (Fin.castAdd r s))
    (hsecond : ∀ s : Fin r, F b s.val = (A * C) ⟨s.val, by omega⟩) :
    flagDet F (fun t => if t = a then l else if t = b then r else 0) =
      C.det * (chamberMatrix A).det := by
  unfold flagDet
  rw [stackMatrix_two F a b hab]
  have hm : Fin.append (fun s : Fin l => F a s.val) (fun s : Fin r => F b s.val) =
      twoFrameMatrix C (A * C) := by
    simp only [hfirst, hsecond, twoFrameMatrix]
  rw [hm, twoFrameMatrix_det]

/-- Seed agreement in the paper's normalization, assuming only the two
separate chamber/principal-minor evaluations. No seed agreement is assumed. -/
theorem weighted_two_frame_seed {l r d : Nat}
    (F : Fin d → Nat → Fin (l + r) → R) (a b : Fin d) (hab : a < b)
    (A C : Matrix (Fin (l + r)) (Fin (l + r)) R)
    (hfirst : ∀ s : Fin l, F a s.val = C (Fin.castAdd r s))
    (hsecond : ∀ s : Fin r, F b s.val = (A * C) ⟨s.val, by omega⟩)
    (Qroot Qhere x : R) (hprincipal : Qroot * C.det = Qhere)
    (hchamber : Qhere * (chamberMatrix A).det = x) :
    Qroot * flagDet F (fun t => if t = a then l else if t = b then r else 0) = x := by
  rw [flagDet_two_frame F a b hab A C hfirst hsecond, ← mul_assoc,
    hprincipal, hchamber]

end FanIdentity.Full.FlagDeterminants
