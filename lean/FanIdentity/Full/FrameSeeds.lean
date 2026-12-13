import FanIdentity.Full.TargetExtraction

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators
open Matrix

variable {K : Type*} [Field K]

/-- Prefix rows of the concrete frame product, in a leading set of columns. -/
def framePrefixes {n : Nat} (A : Nat → Matrix (Fin n) (Fin n) K)
    (j : Nat) (hj : j ≤ n) (t a : Nat) (c : Fin j) : K :=
  matrixRows (frame A t) a (Fin.castLE hj c)

/-- The full seed evaluation for the concrete matrix products, using only
individual transition principal/chamber minors. Consecutive frame positions
and upper triangularity are explicitly checked in the proof. -/
theorem frame_seed_evaluation {n l r d : Nat}
    (A : Nat → Matrix (Fin n) (Fin n) K) (hA : ∀ t, UpperTriangular (A t))
    (hj : l + r ≤ n) (a b : Fin d) (hab : b.val = a.val + 1)
    (Q : Nat → K)
    (hprincipal : ∀ t, Q t * (leading (l + r) hj (A t)).det = Q (t + 1))
    (x : K) (hchamber : Q a.val * (chamberMatrix (leading (l + r) hj (A a.val))).det = x) :
    Q 0 * flagDet (fun (t : Fin d) => framePrefixes A (l + r) hj t.val)
      (fun t => if t = a then l else if t = b then r else 0) = x := by
  let C := leading (l + r) hj (frame A a.val)
  let B := leading (l + r) hj (A a.val)
  have hfirst : ∀ s : Fin l,
      framePrefixes A (l + r) hj a.val s.val = C (Fin.castAdd r s) := by
    intro s
    funext c
    simp only [framePrefixes, matrixRows, C, leading, Matrix.submatrix_apply]
    rw [dif_pos (show s.val < n by omega)]
    rfl
  have hsecond : ∀ s : Fin r,
      framePrefixes A (l + r) hj b.val s.val = (B * C) ⟨s.val, by omega⟩ := by
    intro s
    funext c
    have hprod := leading_mul (l + r) hj (A a.val) (frame A a.val)
      (frame_upperTriangular A hA a.val)
    have heq := congrFun (congrFun hprod (⟨s.val, by omega⟩ : Fin (l + r))) c
    simpa only [framePrefixes, hab, frame, matrixRows,
      dif_pos (show s.val < n by omega), leading, Matrix.submatrix_apply, B, C] using heq
  exact weighted_two_frame_seed _ a b (by change a.val < b.val; omega) B C
    hfirst hsecond (Q 0) (Q a.val) x
    (frame_principal A hA (l + r) hj Q hprincipal a.val) hchamber

end FanIdentity.Full.FlagDeterminants
