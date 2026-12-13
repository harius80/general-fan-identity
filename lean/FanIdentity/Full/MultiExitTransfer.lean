import FanIdentity.Full.Frames
import FanIdentity.Full.PathDeterminants
import Mathlib.Data.Matrix.Block

namespace FanIdentity.Full.MultiExitTransfer

open scoped BigOperators
open Matrix FlagDeterminants

variable {R : Type*} [CommRing R] {k n : Nat}

/-- Active ports and the distinct absorbing ports for every physical side. -/
abbrev State (k n : Nat) := Fin n ⊕ (Fin k × Fin n)

/-- One full panel followed by the choice of continuing or terminating.
Matrices use destination rows and source columns. -/
def stage (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) :
    Matrix (State k n) (State k n) R :=
  Matrix.fromBlocks (T t) 0
    (fun s j => if s.1.val = t then T t s.2 j else 0) 1

/-- Full destination-by-source transfer through the first `t` panels. -/
def transfer (T : Nat → Matrix (Fin n) (Fin n) R) :
    Nat → Matrix (State k n) (State k n) R
  | 0 => 1
  | t + 1 => stage T t * transfer T t

def terminalPrefix (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) :
    Matrix (Fin k × Fin n) (Fin n) R :=
  fun s j => if s.1.val < t then frame T (s.1.val + 1) s.2 j else 0

theorem terminalPrefix_step (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) :
    (show Matrix (Fin k × Fin n) (Fin n) R from
      fun s j => if s.1.val = t then T t s.2 j else 0) * frame T t +
      terminalPrefix T t = terminalPrefix T (t + 1) := by
  ext s j
  by_cases he : s.1.val = t
  · simp only [Matrix.add_apply, Matrix.mul_apply, he, ↓reduceIte,
      terminalPrefix, lt_self_iff_false, Nat.lt_succ_self, add_zero, frame]
  · by_cases hl : s.1.val < t
    · simp [Matrix.add_apply, Matrix.mul_apply, he, terminalPrefix, hl,
        show s.1.val < t + 1 by omega]
    · simp [Matrix.add_apply, Matrix.mul_apply, he, terminalPrefix, hl,
        show ¬s.1.val < t + 1 by omega]

/-- Explicit full block transfer: old exits persist unchanged, active paths
carry the usual matrix product, and each exit records its stopping product. -/
theorem transfer_blocks (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) :
    transfer (k := k) T t = Matrix.fromBlocks (frame T t) 0 (terminalPrefix T t) 1 := by
  induction t with
  | zero =>
    simp only [transfer, frame]
    exact Matrix.fromBlocks_one.symm
  | succ t ih =>
    rw [transfer, ih]
    simp only [stage, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, terminalPrefix_step, frame]

theorem transfer_active (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) (i j : Fin n) :
    transfer (k := k) T t (Sum.inl i) (Sum.inl j) = frame T t i j := by
  rw [transfer_blocks]
  rfl

/-- The single-particle multi-exit transfer is exactly the specified frame
entry. This identity is established from the explicit absorbing network. -/
theorem transfer_terminal (T : Nat → Matrix (Fin n) (Fin n) R)
    (t : Nat) (s : Fin k) (i j : Fin n) (hs : s.val < t) :
    transfer T t (Sum.inr (s, i)) (Sum.inl j) = frame T (s.val + 1) i j := by
  rw [transfer_blocks]
  exact if_pos hs

theorem transfer_future_terminal (T : Nat → Matrix (Fin n) (Fin n) R)
    (t : Nat) (s : Fin k) (i j : Fin n) (hs : t ≤ s.val) :
    transfer T t (Sum.inr (s, i)) (Sum.inl j) = 0 := by
  rw [transfer_blocks]
  exact if_neg (show ¬s.val < t by omega)

/-- The same concrete layers in the source-row convention of the proved
layered LGV theorem, stored in its reverse chronological order. -/
def layers (T : Nat → Matrix (Fin n) (Fin n) R) :
    Nat → List (Matrix (State k n) (State k n) R)
  | 0 => []
  | t + 1 => (stage T t).transpose :: layers T t

theorem layers_transfer (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) :
    PathDeterminants.transfer (layers (k := k) T t) = (transfer T t).transpose := by
  induction t with
  | zero => simp [layers, transfer, PathDeterminants.transfer]
  | succ t ih => simp [layers, transfer, PathDeterminants.transfer, ih, Matrix.transpose_mul]

theorem layers_terminal (T : Nat → Matrix (Fin n) (Fin n) R)
    (t : Nat) (s : Fin k) (i j : Fin n) (hs : s.val < t) :
    PathDeterminants.transfer (layers T t) (Sum.inl j) (Sum.inr (s, i)) =
      frame T (s.val + 1) i j := by
  rw [layers_transfer]
  exact transfer_terminal T t s i j hs

/-- The panel-only layer fixes every absorbing port. -/
def panelLayer (A : Matrix (Fin n) (Fin n) R) : Matrix (State k n) (State k n) R :=
  Matrix.fromBlocks A 0 0 1

/-- A separate exit branch layer ensures paths which exit and paths which
continue have both visited the same panel-output port before branching. -/
def branchLayer (t : Nat) : Matrix (State k n) (State k n) R :=
  Matrix.fromBlocks 1 0
    (fun s j => if s.1.val = t then (1 : Matrix (Fin n) (Fin n) R) s.2 j else 0) 1

theorem branch_after_panel (T : Nat → Matrix (Fin n) (Fin n) R) (t : Nat) :
    branchLayer (k := k) t * panelLayer (T t) = stage T t := by
  simp only [branchLayer, panelLayer, stage, Matrix.fromBlocks_multiply,
    Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  congr 1
  ext s j
  by_cases hs : s.1.val = t
  · simp only [Matrix.mul_apply, hs, if_true]
    simpa only [Matrix.mul_apply] using congrFun (congrFun (Matrix.one_mul (T t)) s.2) j
  · simp [Matrix.mul_apply, hs]

end FanIdentity.Full.MultiExitTransfer
