import FanIdentity.Full.Frames
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators
open Matrix

variable {R : Type*} [CommRing R]

/-- An initial block of identity rows deletes the same initial columns,
with positive sign. -/
theorem det_identity_prefix {l r : Nat}
    (M : Matrix (Fin (l + r)) (Fin (l + r)) R)
    (hprefix : ∀ i : Fin l, M (Fin.castAdd r i) =
      (1 : Matrix (Fin (l + r)) (Fin (l + r)) R) (Fin.castAdd r i)) :
    M.det = (M.submatrix (Fin.natAdd l) (Fin.natAdd l)).det := by
  have hm : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (1 : Matrix (Fin l) (Fin l) R) 0
        (M.submatrix (Fin.natAdd l) (Fin.castAdd r))
        (M.submatrix (Fin.natAdd l) (Fin.natAdd l)) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [hprefix, Matrix.one_apply]
      | inr j =>
        have hij : Fin.castAdd r i ≠ Fin.natAdd l j := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        simp [hprefix, hij]
    | inr i => cases j <;> rfl
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul] using hd

theorem stackMatrix_after_first {l r d : Nat}
    (C : Fin (d + 1) → Nat → Fin (l + r) → R)
    (q : Fin (d + 1) → Nat) (hq0 : q 0 = l) :
    (stackMatrix C q).submatrix (Fin.natAdd l) (Fin.natAdd l) =
      stackMatrix (fun t a c => C t.succ a (Fin.natAdd l c))
        (fun t : Fin d => q t.succ) := by
  ext a c
  simp only [Matrix.submatrix_apply, stackMatrix, stackRows, Fin.val_natAdd]
  rw [List.getD_append_right _ _ _ _ (by simp [hq0])]
  simp only [List.length_ofFn, hq0, Nat.add_sub_cancel_left]
  let f : (Fin (l + r) → R) → (Fin r → R) := fun v c => v (Fin.natAdd l c)
  have hf0 : f 0 = 0 := rfl
  have h := List.getD_map (l := stackRows (fun t : Fin d => C t.succ)
      (fun t : Fin d => q t.succ)) (d := 0) (n := a.val) f
  rw [hf0, ← stackRows_map] at h
  exact (congrFun h c).symm

/-- Actual target-minor reduction after the first identity frame. -/
theorem flagDet_identity_frame_reduction {l r d : Nat}
    (C : Fin (d + 1) → Nat → Fin (l + r) → R)
    (q : Fin (d + 1) → Nat) (hq0 : q 0 = l)
    (hC0 : ∀ i : Fin l, C 0 i.val =
      (1 : Matrix (Fin (l + r)) (Fin (l + r)) R) (Fin.castAdd r i)) :
    flagDet C q =
      flagDet (fun (t : Fin d) (a : Nat) (c : Fin r) => C t.succ a (Fin.natAdd l c))
        (fun t : Fin d => q t.succ) := by
  unfold flagDet
  rw [det_identity_prefix (stackMatrix C q)]
  · rw [stackMatrix_after_first C q hq0]
  · intro i
    rw [stackMatrix_first_block C q (Fin.castAdd r i) (by simpa [hq0] using i.isLt)]
    exact hC0 i

theorem stackRows_prod {d : Nat} (w : Fin d → Nat → R) (q : Fin d → Nat) :
    (stackRows w q).prod = ∏ t : Fin d, ∏ a : Fin (q t), w t a.val := by
  induction d with
  | zero => simp [stackRows]
  | succ d ih => simp [stackRows, ih, Fin.prod_univ_succ, List.prod_ofFn]

/-- The selected row labels, including their frame, in literal stack order. -/
def rowLabels {d n : Nat} (q : Fin d → Nat) (hq : ∑ t, q t = n) :
    Fin n → Fin d × Nat :=
  listTuple (stackRows (fun t a => (t, a)) q)
    ((stackRows_length (fun t a => (t, a)) q).trans hq)

theorem stackRows_ofFn_labels {V : Type*} {d n : Nat}
    (C : Fin d → Nat → V) (q : Fin d → Nat) (hq : ∑ t, q t = n) :
    stackRows C q = List.ofFn (fun i => C (rowLabels q hq i).1 (rowLabels q hq i).2) := by
  let f : Fin d × Nat → V := fun p => C p.1 p.2
  have h := stackRows_map f (fun t a => (t, a)) q
  change stackRows C q = _ at h
  rw [h, ← ofFn_listTuple (stackRows (fun t a => (t, a)) q)
    ((stackRows_length (fun t a => (t, a)) q).trans hq), List.map_ofFn]
  rfl

theorem stackMatrix_labels {d n : Nat}
    (C : Fin d → Nat → Fin n → R) (q : Fin d → Nat) (hq : ∑ t, q t = n)
    (i : Fin n) :
    stackMatrix C q i = C (rowLabels q hq i).1 (rowLabels q hq i).2 := by
  unfold stackMatrix
  rw [stackRows_ofFn_labels C q hq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
    ↓reduceDIte, Option.getD_some]

theorem prod_rowLabels {d n : Nat}
    (w : Fin d → Nat → R) (q : Fin d → Nat) (hq : ∑ t, q t = n) :
    (∏ i : Fin n, w (rowLabels q hq i).1 (rowLabels q hq i).2) =
      ∏ t : Fin d, ∏ a : Fin (q t), w t a.val := by
  rw [← stackRows_prod, stackRows_ofFn_labels w q hq, List.prod_ofFn]

/-- Extracting all frame-row and column gauges from a literal stacked minor.
The row product is evaluated explicitly over the selected prefixes. -/
theorem flagDet_row_column_gauge {d n : Nat}
    (C : Fin d → Nat → Fin n → R) (q : Fin d → Nat) (hq : ∑ t, q t = n)
    (w : Fin d → Nat → R) (v : Fin n → R) :
    flagDet (fun t a c => w t a * C t a c * v c) q =
      (∏ t : Fin d, ∏ a : Fin (q t), w t a.val) * (∏ c : Fin n, v c) * flagDet C q := by
  have hm : stackMatrix (fun t a c => w t a * C t a c * v c) q =
      Matrix.diagonal (fun i => w (rowLabels q hq i).1 (rowLabels q hq i).2) *
        stackMatrix C q * Matrix.diagonal v := by
    ext i c
    rw [stackMatrix_labels _ q hq i, Matrix.mul_diagonal, Matrix.diagonal_mul,
      stackMatrix_labels C q hq i]
  unfold flagDet
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    prod_rowLabels w q hq]
  ring

section ConcreteFrames

variable {K : Type*} [Field K]

/-- Extend a finite matrix to a frame indexed by all natural row labels.
Only genuine prefix rows are used when the selected counts fit the size. -/
def matrixRows {n : Nat} (M : Matrix (Fin n) (Fin n) K) (a : Nat) : Fin n → K :=
  if h : a < n then M ⟨a, h⟩ else 0

/-- Extension of a diagonal gauge to unused row indices. -/
def extendedDiagonal {n : Nat} (q : Fin n → K) (a : Nat) : K :=
  if h : a < n then q ⟨a, h⟩ else 1

theorem matrixRows_frame_gauge {n : Nat}
    (T : Nat → Matrix (Fin n) (Fin n) K) (Q : Nat → Fin n → K)
    (hQ : ∀ t i, Q t i ≠ 0) (t a : Nat) (c : Fin n) :
    matrixRows (frame (gaugedTransition T Q) t) a c =
      extendedDiagonal (Q t) a * matrixRows (frame T t) a c * (Q 0 c)⁻¹ := by
  unfold matrixRows extendedDiagonal
  split_ifs with h
  · exact frame_diagonal_gauge_apply T Q hQ t ⟨a, h⟩ c
  · simp

/-- The complete diagonal extraction at the target. `q 0` is the first
identity-frame prefix (paper α₁); the remaining counts are α₂,...,αₖ₊₁.
The product of selected Q rows and the denominator of retained Q₁ columns
are derived from the actual matrices. -/
theorem frame_target_extraction {l r d : Nat}
    (T : Nat → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (Q : Nat → Fin (l + r) → K) (hQ : ∀ t i, Q t i ≠ 0)
    (q : Fin (d + 1) → Nat) (hq0 : q 0 = l)
    (hqtail : ∑ t : Fin d, q t.succ = r) :
    flagDet (fun (t : Fin (d + 1)) a =>
        matrixRows (frame (gaugedTransition T Q) t.val) a) q =
      ((∏ t : Fin d, ∏ a : Fin (q t.succ), extendedDiagonal (Q (t.val + 1)) a.val) /
        (∏ c : Fin r, Q 0 (Fin.natAdd l c))) *
      flagDet (fun (t : Fin d) a (c : Fin r) =>
        matrixRows (frame T (t.val + 1)) a (Fin.natAdd l c))
        (fun t : Fin d => q t.succ) := by
  rw [flagDet_identity_frame_reduction _ q hq0 (by
    intro i
    simp [frame, matrixRows, show i.val < l + r by omega]
    rfl)]
  have hframes :
      (fun (t : Fin d) a (c : Fin r) =>
        matrixRows (frame (gaugedTransition T Q) t.succ.val) a (Fin.natAdd l c)) =
      (fun (t : Fin d) a (c : Fin r) =>
        extendedDiagonal (Q (t.val + 1)) a *
          matrixRows (frame T (t.val + 1)) a (Fin.natAdd l c) *
            (Q 0 (Fin.natAdd l c))⁻¹) := by
    funext t a c
    exact matrixRows_frame_gauge T Q hQ (t.val + 1) a (Fin.natAdd l c)
  rw [hframes, flagDet_row_column_gauge _ _ hqtail]
  simp only [Finset.prod_inv_distrib, div_eq_mul_inv]

/-- Multiplication by the scalar Q₁(n) yields the exact target formula
X_p = Q₁(n) E_p L_p. -/
theorem weighted_frame_target_extraction {l r d : Nat}
    (T : Nat → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (Q : Nat → Fin (l + r) → K) (hQ : ∀ t i, Q t i ≠ 0)
    (q : Fin (d + 1) → Nat) (hq0 : q 0 = l)
    (hqtail : ∑ t : Fin d, q t.succ = r) (boundary : K) :
    boundary * flagDet (fun (t : Fin (d + 1)) a =>
        matrixRows (frame (gaugedTransition T Q) t.val) a) q =
      boundary *
        ((∏ t : Fin d, ∏ a : Fin (q t.succ), extendedDiagonal (Q (t.val + 1)) a.val) /
          (∏ c : Fin r, Q 0 (Fin.natAdd l c))) *
        flagDet (fun (t : Fin d) a (c : Fin r) =>
          matrixRows (frame T (t.val + 1)) a (Fin.natAdd l c))
          (fun t : Fin d => q t.succ) := by
  rw [frame_target_extraction T Q hQ q hq0 hqtail, mul_assoc]

end ConcreteFrames

end FanIdentity.Full.FlagDeterminants
