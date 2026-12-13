import FanIdentity.Full.SweepNetwork
import FanIdentity.Full.Frames
import Mathlib.Tactic.NoncommRing

namespace FanIdentity.Full.ChipTransfer

open scoped BigOperators
open Matrix

variable {R : Type*} [CommRing R] {n : Nat}

def rowMask (A : Matrix (Fin n) (Fin n) R) (t : Nat) : Matrix (Fin n) (Fin n) R :=
  fun u v => if u.val = t then A u v else 0

def rowPrefix (A : Matrix (Fin n) (Fin n) R) (t : Nat) : Matrix (Fin n) (Fin n) R :=
  fun u v => if u.val < t then A u v else 0

def chip (A : Matrix (Fin n) (Fin n) R) (t : Nat) : Matrix (Fin n) (Fin n) R :=
  1 + rowMask A t

/-- Source-row transfer through the first `t` vertices of a forward DAG. -/
def sweepPrefix (A : Matrix (Fin n) (Fin n) R) : Nat → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | t + 1 => sweepPrefix A t * chip A t

def Forward (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ u v, v ≤ u → A u v = 0

theorem rowPrefix_succ (A : Matrix (Fin n) (Fin n) R) (t : Nat) :
    rowPrefix A (t + 1) = rowPrefix A t + rowMask A t := by
  ext u v
  simp only [rowPrefix, rowMask, Matrix.add_apply]
  split_ifs <;> first | omega | simp_all

theorem rowMask_mul_prefix (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (t s : Nat) (hs : s ≤ t + 1) : rowMask A t * rowPrefix A s = 0 := by
  ext u v
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro w hw
  simp only [rowMask, rowPrefix]
  split_ifs with hu hw
  · rw [hA u w (by change w.val ≤ u.val; omega), zero_mul]
  all_goals simp

theorem rowMask_mul_self (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (t : Nat) : rowMask A t * rowMask A t = 0 := by
  ext u v
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro w hw
  simp only [rowMask]
  split_ifs with hu hw
  · rw [hA u w (by change w.val ≤ u.val; omega), zero_mul]
  all_goals simp

theorem prefix_inverse (A : Matrix (Fin n) (Fin n) R) (hA : Forward A) (t : Nat) :
    (1 - rowPrefix A t) * sweepPrefix A t = 1 := by
  induction t with
  | zero =>
    have hz : rowPrefix A 0 = 0 := by ext u v; simp [rowPrefix]
    simp [sweepPrefix, hz]
  | succ t ih =>
    have hinv : 1 - rowPrefix A (t + 1) = (1 - rowMask A t) * (1 - rowPrefix A t) := by
      rw [rowPrefix_succ]
      have hz := rowMask_mul_prefix A hA t t (by omega)
      calc
        _ = (1 - rowMask A t) * (1 - rowPrefix A t) - rowMask A t * rowPrefix A t := by
          noncomm_ring
        _ = _ := by rw [hz, sub_zero]
    rw [hinv, sweepPrefix]
    calc
      _ = (1 - rowMask A t) * ((1 - rowPrefix A t) * sweepPrefix A t) * chip A t := by
        simp only [Matrix.mul_assoc]
      _ = (1 - rowMask A t) * (1 + rowMask A t) := by rw [ih, Matrix.mul_one]; rfl
      _ = 1 - rowMask A t * rowMask A t := by noncomm_ring
      _ = 1 := by rw [rowMask_mul_self A hA, sub_zero]

theorem full_inverse (A : Matrix (Fin n) (Fin n) R) (hA : Forward A) :
    (1 - A) * sweepPrefix A n = 1 := by
  have he : rowPrefix A n = A := by ext u v; simp [rowPrefix, u.isLt]
  simpa only [he] using prefix_inverse A hA n

/-- Full outgoing path recursion for the actual forward sweep product. -/
theorem full_outgoing (A : Matrix (Fin n) (Fin n) R) (hA : Forward A) :
    sweepPrefix A n = 1 + A * sweepPrefix A n := by
  have hi := full_inverse A hA
  rw [sub_mul, Matrix.one_mul] at hi
  exact sub_eq_iff_eq_add.mp hi

theorem full_incoming (A : Matrix (Fin n) (Fin n) R) (hA : Forward A) :
    sweepPrefix A n = 1 + sweepPrefix A n * A := by
  have hi := Matrix.mul_eq_one_comm.mp (full_inverse A hA)
  rw [mul_sub, Matrix.mul_one] at hi
  exact sub_eq_iff_eq_add.mp hi

theorem full_outgoing_entry (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (u v : Fin n) :
    sweepPrefix A n u v = (if u = v then 1 else 0) + ∑ w : Fin n, A u w * sweepPrefix A n w v := by
  conv_lhs => rw [full_outgoing A hA]
  rfl

theorem chip_upperTriangular (A : Matrix (Fin n) (Fin n) R) (hA : Forward A) (t : Nat) :
    FlagDeterminants.UpperTriangular (chip A t) := by
  intro u v huv
  simp [chip, rowMask, ne_of_gt huv, hA u v (le_of_lt huv)]

theorem sweepPrefix_upperTriangular (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (t : Nat) : FlagDeterminants.UpperTriangular (sweepPrefix A t) := by
  induction t with
  | zero => intro u v huv; simp [sweepPrefix, ne_of_gt huv]
  | succ t ih =>
    exact FlagDeterminants.upperTriangular_mul _ _ ih (chip_upperTriangular A hA t)

theorem full_no_backward (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (u v : Fin n) (huv : v < u) : sweepPrefix A n u v = 0 :=
  sweepPrefix_upperTriangular A hA n u v huv

theorem full_diagonal (A : Matrix (Fin n) (Fin n) R) (hA : Forward A) (u : Fin n) :
    sweepPrefix A n u u = 1 := by
  rw [full_outgoing_entry A hA]
  have hz : (∑ w : Fin n, A u w * sweepPrefix A n w u) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    by_cases hwu : w ≤ u
    · rw [hA u w hwu, zero_mul]
    · rw [full_no_backward A hA w u (by omega), mul_zero]
  simp only [hz, add_zero, ite_true]

/-- The outgoing recursion characterizes the full transfer without any
path enumeration or invertibility assumption beyond forwardness. -/
theorem outgoing_unique (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (P : Matrix (Fin n) (Fin n) R) (hP : P = 1 + A * P) : P = sweepPrefix A n := by
  have hleft : (1 - A) * P = 1 := by
    rw [sub_mul, Matrix.one_mul]
    exact sub_eq_iff_eq_add.mpr hP
  calc
    P = (sweepPrefix A n * (1 - A)) * P := by rw [Matrix.mul_eq_one_comm.mp (full_inverse A hA), Matrix.one_mul]
    _ = sweepPrefix A n := by rw [Matrix.mul_assoc, hleft, Matrix.mul_one]

def layers (A : Matrix (Fin n) (Fin n) R) : Nat → List (Matrix (Fin n) (Fin n) R)
  | 0 => []
  | t + 1 => chip A t :: layers A t

theorem layers_transfer (A : Matrix (Fin n) (Fin n) R) (t : Nat) :
    PathDeterminants.transfer (layers A t) = sweepPrefix A t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [layers, PathDeterminants.transfer, ih, sweepPrefix]

theorem layers_eq_range (A : Matrix (Fin n) (Fin n) R) (t : Nat) :
    layers A t = (List.range t).map (fun u => chip A (t - 1 - u)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [layers, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    apply List.map_congr_left
    intro u hu
    congr 1
    simp only [Nat.succ_eq_add_one]
    omega

section EdgeWeights

def adjacency (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) : Matrix (Fin n) (Fin n) R :=
  fun u v => if E u v then ↑(W u v) else 0

theorem adjacency_forward (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) (hE : ∀ u v, E u v → u < v) :
    Forward (adjacency E W) := by
  intro u v hv
  simp only [adjacency]
  exact if_neg (fun he => (not_lt_of_ge hv) (hE u v he))

theorem chip_eq_sweepChip (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) (hE : ∀ u v, E u v → u < v) (t : Nat) :
    chip (adjacency E W) t = SweepNetwork.chip E W t := by
  ext u v
  by_cases huv : u = v
  · subst v
    simp [chip, rowMask, adjacency, SweepNetwork.chip,
      show ¬E u u from fun he => lt_irrefl _ (hE u u he)]
  · simp only [chip, rowMask, adjacency, SweepNetwork.chip, Matrix.add_apply,
      Matrix.one_apply, if_neg huv, zero_add]
    split_ifs <;> simp_all

theorem sweep_transfer (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) (hE : ∀ u v, E u v → u < v) :
    PathDeterminants.transfer (SweepNetwork.layers E W) = sweepPrefix (adjacency E W) n := by
  rw [← layers_transfer, layers_eq_range]
  congr 1
  unfold SweepNetwork.layers
  apply List.map_congr_left
  intro u hu
  exact (chip_eq_sweepChip E W hE _).symm

theorem sweep_outgoing_entry (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) (hE : ∀ u v, E u v → u < v) (u v : Fin n) :
    PathDeterminants.transfer (SweepNetwork.layers E W) u v =
      (if u = v then 1 else 0) +
        ∑ w : Fin n, (if E u w then (W u w : R) else 0) *
          PathDeterminants.transfer (SweepNetwork.layers E W) w v := by
  rw [sweep_transfer E W hE]
  exact full_outgoing_entry _ (adjacency_forward E W hE) u v

theorem sweep_no_backward (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) (hE : ∀ u v, E u v → u < v)
    (u v : Fin n) (huv : v < u) :
    PathDeterminants.transfer (SweepNetwork.layers E W) u v = 0 := by
  rw [sweep_transfer E W hE]
  exact full_no_backward _ (adjacency_forward E W hE) u v huv

theorem sweep_diagonal (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) (hE : ∀ u v, E u v → u < v) (u : Fin n) :
    PathDeterminants.transfer (SweepNetwork.layers E W) u u = 1 := by
  rw [sweep_transfer E W hE]
  exact full_diagonal _ (adjacency_forward E W hE) u

end EdgeWeights
end FanIdentity.Full.ChipTransfer
