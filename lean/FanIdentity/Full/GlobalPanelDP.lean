import FanIdentity.Full.TriangularDP
import FanIdentity.Full.Frames

namespace FanIdentity.Full

open scoped BigOperators
open Matrix FlagDeterminants TriangularNetwork

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem frame_shift_right {n : Nat} (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) :
    frame T (t + 1) = frame (fun s => T (s + 1)) t * T 0 := by
  induction t with
  | zero => simp [frame]
  | succ t ih =>
    change T (t + 1) * frame T (t + 1) =
      (T (t + 1) * frame (fun s => T (s + 1)) t) * T 0
    rw [ih, Matrix.mul_assoc]

/-- The local two-neighbour path recursion, together with the literal seam
identification, composes into the ordered matrix product. This includes
every number of panels and every source and terminal port. -/
theorem panels_compose (n exit : Nat) (x : Nat → Nat → Nat → Rˣ)
    (sink source : Fin n) (F : Nat → Nat → Nat → R)
    (hstep : ∀ t, t ≤ exit → ∀ i j, i < j → j < n →
      F t i j = (↑(x t (i + 1) (j + 1) / x t (i + 1) j) : R) * F t i (j - 1) +
        ↑(x t i j / x t (i + 1) j) * F t (i + 1) j)
    (hfinal : ∀ i, i < n → F exit i i = if i = sink.val then 1 else 0)
    (hseam : ∀ t, t < exit → ∀ i, i < n → F t i i = F (t + 1) 0 i) :
    F 0 0 source.val =
      frame (fun t => panelMatrix n (x t)) (exit + 1) sink source := by
  induction exit generalizing x F source with
  | zero =>
    have he := panelMatrix_of_grid_dp n (x 0) sink source (F 0) hfinal
      (hstep 0 (by omega))
    simpa only [frame, Matrix.mul_one] using he
  | succ exit ih =>
    let T := fun t => panelMatrix n (x t)
    have htail : ∀ j : Fin n, F 1 0 j.val =
        frame (fun t => T (t + 1)) (exit + 1) sink j := by
      intro j
      exact ih (fun t => x (t + 1)) j (fun t => F (t + 1))
        (fun t ht => hstep (t + 1) (by omega)) hfinal
        (fun t ht => hseam (t + 1) (by omega))
    have hfirst := panelMatrix_of_boundary_dp n (x 0)
      (fun j => frame (fun t => T (t + 1)) (exit + 1) sink j) source (F 0)
      (fun j => (hseam 0 (by omega) j.val j.isLt).trans (htail j))
      (hstep 0 (by omega))
    rw [hfirst]
    conv_rhs => rw [frame_shift_right]
    change (∑ j : Fin n, T 0 j source * frame (fun t => T (t + 1)) (exit + 1) sink j) = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _

end FanIdentity.Full
