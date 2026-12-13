import FanIdentity.Full.FlagDeterminants
import Mathlib.Data.List.GetD

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators
open Matrix

variable {R : Type*} [CommRing R]

/-- Laplace expansion removes a signed last-coordinate first row with no
remaining sign. This is the elementary step in the signed frame reduction. -/
theorem det_drop_signed_first {n : Nat} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ c, M 0 c = if c = Fin.last n then (-1 : R) ^ n else 0) :
    M.det = (M.submatrix Fin.succ Fin.castSucc).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [hrow, mul_ite, mul_zero, ite_mul, zero_mul]
  have hp : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← mul_pow]; simp
  simp [Fin.succAbove_last, hp]

/-- Removing any number of signed reverse-coordinate prefix rows gives
exactly the lower-left minor; all expansion signs cancel. -/
theorem det_signed_reverse_prefix (j u : Nat)
    (M : Matrix (Fin (j + u)) (Fin (j + u)) R)
    (hprefix : ∀ r c, r.val < u →
      M r c = if c.val + r.val + 1 = j + u then (-1 : R) ^ c.val else 0) :
    M.det = Matrix.det (fun r c : Fin j =>
      M ⟨u + r.val, by omega⟩ ⟨c.val, by omega⟩) := by
  induction u with
  | zero =>
    congr 1
    ext r c
    simp
  | succ u ih =>
    simp only [Nat.add_succ] at M hprefix ⊢
    have hrow : ∀ c : Fin (j + u + 1),
        M 0 c = if c = Fin.last (j + u) then (-1 : R) ^ (j + u) else 0 := by
      intro c
      rw [hprefix 0 c (by simp)]
      by_cases hc : c = Fin.last (j + u)
      · subst c; simp
      · have hv : c.val ≠ j + u := fun h => hc (Fin.ext h)
        simp [hc, hv]
    rw [det_drop_signed_first M hrow]
    have hnext : ∀ r c : Fin (j + u), r.val < u →
        (M.submatrix Fin.succ Fin.castSucc) r c =
          if c.val + r.val + 1 = j + u then (-1 : R) ^ c.val else 0 := by
      intro r c hr
      rw [Matrix.submatrix_apply, hprefix r.succ c.castSucc (by simpa using hr)]
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
    rw [ih (M.submatrix Fin.succ Fin.castSucc) hnext]
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply]
    congr 1
    apply Fin.ext
    simp
    omega

theorem stackMatrix_first_block {n d : Nat}
    (C : Fin (d + 1) → Nat → Fin n → R) (q : Fin (d + 1) → Nat)
    (r : Fin n) (hr : r.val < q 0) :
    stackMatrix C q r = C 0 r.val := by
  unfold stackMatrix
  rw [stackRows, List.getD_append _ _ _ _ (by simpa using hr)]
  simp [hr]

/-- Removing the initial frame rows and final columns leaves exactly the
ordered stack of the remaining frames restricted to the retained columns. -/
theorem stackMatrix_tail_minor {j u d : Nat}
    (C : Fin (d + 1) → Nat → Fin (j + u) → R)
    (q : Fin (d + 1) → Nat) (hq0 : q 0 = u) :
    (fun r c : Fin j => stackMatrix C q ⟨u + r.val, by omega⟩ ⟨c.val, by omega⟩) =
      stackMatrix (fun t r c => C t.succ r ⟨c.val, by omega⟩)
        (fun t : Fin d => q t.succ) := by
  ext r c
  unfold stackMatrix
  rw [stackRows, List.getD_append_right _ _ _ _ (by simp [hq0])]
  simp only [List.length_ofFn, hq0, Nat.add_sub_cancel_left]
  let f : (Fin (j + u) → R) → (Fin j → R) :=
    fun v c => v ⟨c.val, by omega⟩
  have hf0 : f 0 = 0 := rfl
  have h := List.getD_map (l := stackRows (fun t : Fin d => C t.succ)
      (fun t : Fin d => q t.succ)) (d := 0) (n := r.val) f
  rw [hf0, ← stackRows_map] at h
  exact (congrFun h c).symm

/-- The paper's signed `C₀` frame removes itself without a sign. The result
is the smaller determinant of the other frame prefixes in the first `j`
columns. No invertibility or independence is required. -/
theorem flagDet_signed_frame_reduction {j u d : Nat}
    (C : Fin (d + 1) → Nat → Fin (j + u) → R)
    (q : Fin (d + 1) → Nat) (hq0 : q 0 = u)
    (hC0 : ∀ (r : Nat) (c : Fin (j + u)), r < u →
      C 0 r c = if c.val + r + 1 = j + u then (-1 : R) ^ c.val else 0) :
    flagDet C q =
      flagDet (fun (t : Fin d) (r : Nat) (c : Fin j) => C t.succ r ⟨c.val, by omega⟩)
        (fun t : Fin d => q t.succ) := by
  unfold flagDet
  rw [det_signed_reverse_prefix j u (stackMatrix C q)]
  · rw [stackMatrix_tail_minor C q hq0]
  · intro r c hr
    rw [stackMatrix_first_block C q r (by simpa [hq0] using hr)]
    exact hC0 r.val c hr

end FanIdentity.Full.FlagDeterminants
