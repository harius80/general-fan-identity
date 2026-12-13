import FanIdentity.Full.MultiExitTransfer
import FanIdentity.Full.RowLabelBounds

namespace FanIdentity.Full.MultiExitTransfer

open scoped BigOperators
open Matrix FlagDeterminants

variable {R : Type*} [CommRing R] {k n r : Nat}

/-- The terminal corresponding to each selected prefix row, in literal
stack order. The row-port bound is derived from the total selected mass. -/
def selectedExit (q : Fin k → Nat) (hq : ∑ t, q t = r) (hr : r ≤ n)
    (i : Fin r) : State k n :=
  Sum.inr ((rowLabels q hq i).1, ⟨(rowLabels q hq i).2, by
    have hb := rowLabels_bound q hq i
    have hle : q (rowLabels q hq i).1 ≤ r := by
      exact (Finset.single_le_sum (fun t _ => Nat.zero_le (q t))
        (Finset.mem_univ (rowLabels q hq i).1)).trans_eq hq
    omega⟩)

theorem selectedExit_injective (q : Fin k → Nat) (hq : ∑ t, q t = r) (hr : r ≤ n) :
    Function.Injective (selectedExit q hq hr) := by
  intro i j hij
  apply rowLabels_injective q hq
  have he := Sum.inr.inj hij
  apply Prod.ext
  · exact congrArg (fun z : Fin k × Fin n => z.1) he
  · exact congrArg (fun z : Fin k × Fin n => z.2.val) he

/-- The complete transfer minor is the actual stacked multi-exit flag
determinant. The transpose accounts for source-row versus sink-row conventions. -/
theorem transfer_minor_eq_flagDet
    (T : Nat → Matrix (Fin n) (Fin n) R)
    (q : Fin k → Nat) (hq : ∑ t, q t = r) (hr : r ≤ n)
    (sources : Fin r → Fin n) :
    ((PathDeterminants.transfer (layers (k := k) T k)).submatrix
      (fun i => Sum.inl (sources i)) (selectedExit q hq hr)).det =
    flagDet (fun (t : Fin k) a (c : Fin r) =>
      if ha : a < n then frame T (t.val + 1) ⟨a, ha⟩ (sources c) else 0) q := by
  rw [← Matrix.det_transpose]
  unfold flagDet
  congr 1
  ext i j
  rw [stackMatrix_labels _ q hq i]
  change PathDeterminants.transfer (layers T k) (Sum.inl (sources j))
    (selectedExit q hq hr i) = _
  unfold selectedExit
  rw [layers_terminal T k _ _ _ (rowLabels q hq i).1.isLt]
  have hb := rowLabels_bound q hq i
  have hle : q (rowLabels q hq i).1 ≤ r := by
    exact (Finset.single_le_sum (fun t _ => Nat.zero_le (q t))
      (Finset.mem_univ (rowLabels q hq i).1)).trans_eq hq
  rw [dif_pos (by omega)]

/-- Consequently the literal stacked determinant is the signed weight of
actual vertex-disjoint histories in the explicit absorbing network. -/
theorem flagDet_eq_signed_histories
    (T : Nat → Matrix (Fin n) (Fin n) R)
    (q : Fin k → Nat) (hq : ∑ t, q t = r) (hr : r ≤ n)
    (sources : Fin r → Fin n) :
    flagDet (fun (t : Fin k) a (c : Fin r) =>
      if ha : a < n then frame T (t.val + 1) ⟨a, ha⟩ (sources c) else 0) q =
      PathDeterminants.signedDisjointWeight (layers (k := k) T k)
        (fun i => Sum.inl (sources i)) (selectedExit q hq hr) := by
  rw [← transfer_minor_eq_flagDet T q hq hr sources]
  exact PathDeterminants.det_transfer_eq_signed_disjointWeight _ _ _

end FanIdentity.Full.MultiExitTransfer
