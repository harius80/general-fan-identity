import FanIdentity.Full.TriangularNetwork
import FanIdentity.Full.Frames

set_option autoImplicit false

namespace FanIdentity.Full.TriangularNetwork

open FlagDeterminants

variable {R : Type*} [Field R] {n : ℕ}

theorem normalizedPanel_principal_adapter (x : ℕ → ℕ → Rˣ) (j : ℕ) (hj : j ≤ n) :
    (↑(x 0 j) : R) * (leading j hj (normalizedPanel n x)).det = ↑(x j j) := by
  have hm : leading j hj (normalizedPanel n x) =
      (normalizedPanel n x).submatrix (firstSinks hj) (consecutiveSources 0 (by omega : 0+j ≤ n)) := by
    ext r c
    simp [leading,firstSinks,consecutiveSources]
    rfl
  rw [hm]
  simpa using normalizedPanel_chamber_cleared x 0 (by omega : 0+j ≤ n)

theorem normalizedPanel_chamber_adapter (x : ℕ → ℕ → Rˣ)
    (l r : ℕ) (hj : l+r ≤ n) :
    (↑(x 0 (l+r)) : R) *
      (chamberMatrix (leading (l+r) hj (normalizedPanel n x))).det = ↑(x r (l+r)) := by
  have hm : chamberMatrix (leading (l+r) hj (normalizedPanel n x)) =
      (normalizedPanel n x).submatrix (firstSinks (by omega : r ≤ n))
        (consecutiveSources l hj) := by
    ext i j
    simp [chamberMatrix,leading,firstSinks,consecutiveSources]
    rfl
  rw [hm]
  exact normalizedPanel_chamber_cleared x l hj

theorem normalizedPanel_eq_gaugedTransition
    (x : ℕ → ℕ → ℕ → Rˣ) (Q : ℕ → ℕ → Rˣ)
    (hleft : ∀ t j, j ≤ n → x t 0 j = Q t j)
    (hright : ∀ t j, j ≤ n → x t j j = Q (t+1) j) (t : ℕ) :
    normalizedPanel n (x t) =
      gaugedTransition (fun t => panelMatrix n (x t))
        (fun t i => (↑(Q t (i.val+1)) : R)) t := by
  ext i j
  rw [gaugedTransition_apply]
  simp only [normalizedPanel,hright t (i.val+1) (by have := i.isLt; omega),
    hleft t (j.val+1) (by have := j.isLt; omega)]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem panel_principal_cleared
    (x : ℕ → ℕ → ℕ → Rˣ) (Q : ℕ → ℕ → Rˣ)
    (hleft : ∀ t j, j ≤ n → x t 0 j = Q t j)
    (hright : ∀ t j, j ≤ n → x t j j = Q (t+1) j)
    (t j : ℕ) (hj : j ≤ n) :
    (↑(Q t j) : R) * (leading j hj (normalizedPanel n (x t))).det = ↑(Q (t+1) j) := by
  simpa [hleft t j hj,hright t j hj] using normalizedPanel_principal_adapter (x t) j hj

theorem panel_chamber_cleared
    (x : ℕ → ℕ → ℕ → Rˣ) (Q : ℕ → ℕ → Rˣ)
    (hleft : ∀ t j, j ≤ n → x t 0 j = Q t j)
    (t l r : ℕ) (hj : l+r ≤ n) :
    (↑(Q t (l+r)) : R) *
      (chamberMatrix (leading (l+r) hj (normalizedPanel n (x t)))).det = ↑(x t r (l+r)) := by
  simpa [hleft t (l+r) hj] using normalizedPanel_chamber_adapter (x t) l r hj

end FanIdentity.Full.TriangularNetwork
