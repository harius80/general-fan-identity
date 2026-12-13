import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic
import Lean.Elab.Tactic.Omega

/-! Concrete split fan graphs. Panel indices are zero-based, while the target
coordinate `α t` corresponds to the paper's `α_(t+1)`. -/

namespace FanIdentity.Full

/-- Labels for upper (black) triangles: panel, first index, second index. -/
abbrev Black (k n : Nat) := Fin k × Fin n × Fin n

/-- Lower (white) triangles, or white seam connectors. -/
abbrev White (k n : Nat) := (Fin k × Fin n × Fin n) ⊕ (Fin k × Fin n)

def firstAlpha {k : Nat} (α : Fin (k + 1) → Nat) : Nat := α ⟨0, by omega⟩
def lastAlpha {k : Nat} (α : Fin (k + 1) → Nat) : Nat := α (Fin.last k)
def leftAlpha {k : Nat} (α : Fin (k + 1) → Nat) (t : Fin k) : Nat :=
  α t.castSucc
def rightAlpha {k : Nat} (α : Fin (k + 1) → Nat) (t : Fin k) : Nat := α t.succ

/-- The three within-panel U--D adjacencies, with no subtraction convention. -/
@[reducible] def ordinaryAdj (i j r l : Nat) : Prop :=
  (r = i ∧ l = j) ∨ (r + 1 = i ∧ l = j) ∨ (r = i ∧ l = j + 1)

/-- All edges of the full split graph. Validity and deletion are separate masks. -/
def edge {k n : Nat} : Black k n → White k n → Prop
  | (t, i, j), .inl (s, r, l) => t = s ∧ ordinaryAdj i.val j.val r.val l.val
  | (t, i, j), .inr (s, l) =>
      (t = s ∧ i.val = l.val ∧ j.val = l.val) ∨
      (t.val = s.val + 1 ∧ i.val = 0 ∧ j.val = l.val)

instance {k n : Nat} : DecidableRel (@edge k n) := by
  intro b w
  cases b with | mk t ij =>
    cases ij with | mk i j =>
      cases w with
      | inl d => exact inferInstanceAs (Decidable (_ ∧ ordinaryAdj _ _ _ _))
      | inr s => exact inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))

/-- Black vertices after the initial and final source-port deletions. -/
def splitBlack {k n : Nat} (α : Fin (k + 1) → Nat) : Black k n → Prop
  | (t, i, j) => i.val ≤ j.val ∧
      (t.val = 0 → i.val = 0 → j.val < firstAlpha α) ∧
      (t.val + 1 = k → i.val = j.val → j.val < lastAlpha α)

/-- White vertices after the prescribed intermediate exit connectors are deleted. -/
def splitWhite {k n : Nat} (α : Fin (k + 1) → Nat) : White k n → Prop
  | .inl (_, i, j) => i.val < j.val
  | .inr (t, j) => t.val + 1 < k ∧ rightAlpha α t ≤ j.val

/-- Black vertices after both outer cap peelings. -/
def cappedBlack {k n : Nat} (α : Fin (k + 1) → Nat) : Black k n → Prop
  | (t, i, j) => i.val ≤ j.val ∧
      (t.val = 0 → j.val - i.val < firstAlpha α) ∧
      (t.val + 1 = k → i.val < lastAlpha α)

/-- White vertices after both outer cap peelings. -/
def cappedWhite {k n : Nat} (α : Fin (k + 1) → Nat) : White k n → Prop
  | .inl (t, i, j) => i.val < j.val ∧
      (t.val = 0 → j.val - i.val ≤ firstAlpha α) ∧
      (t.val + 1 = k → i.val < lastAlpha α)
  | .inr (t, j) => t.val + 1 < k ∧ rightAlpha α t ≤ j.val

/-- Upper triangles removed by the forced red rectangle in their own panel. -/
def redBlack {k n : Nat} (α : Fin (k + 1) → Nat) : Black k n → Prop
  | (t, i, j) => i.val < rightAlpha α t ∧ j.val - i.val < leftAlpha α t

/-- Lower triangles removed by the forced red rectangle in their own panel. -/
def redWhite {k n : Nat} (α : Fin (k + 1) → Nat) : White k n → Prop
  | .inl (t, i, j) => i.val < rightAlpha α t ∧ j.val - i.val ≤ leftAlpha α t
  | .inr _ => False

def peeledBlack {k n : Nat} (α : Fin (k + 1) → Nat) (b : Black k n) : Prop :=
  cappedBlack α b ∧ ¬ redBlack α b

def peeledWhite {k n : Nat} (α : Fin (k + 1) → Nat) (w : White k n) : Prop :=
  cappedWhite α w ∧ ¬ redWhite α w

/-- The upper-cell table of the theorem, written without truncated panel indexing. -/
def retainedBlack {k n : Nat} (α : Fin (k + 1) → Nat) : Black k n → Prop
  | (t, i, j) => i.val ≤ j.val ∧
      (t.val = 0 → rightAlpha α t ≤ i.val ∧ j.val - i.val < leftAlpha α t) ∧
      (0 < t.val ∧ t.val + 1 < k →
        leftAlpha α t ≤ j.val - i.val ∨ rightAlpha α t ≤ i.val) ∧
      (t.val + 1 = k → i.val < rightAlpha α t ∧ leftAlpha α t ≤ j.val - i.val)

/-- The lower-cell table and the retained seam connectors. -/
def retainedWhite {k n : Nat} (α : Fin (k + 1) → Nat) : White k n → Prop
  | .inl (t, i, j) => i.val < j.val ∧
      (t.val = 0 → rightAlpha α t ≤ i.val ∧ j.val - i.val ≤ leftAlpha α t) ∧
      (0 < t.val ∧ t.val + 1 < k →
        leftAlpha α t + 1 ≤ j.val - i.val ∨ rightAlpha α t ≤ i.val) ∧
      (t.val + 1 = k → i.val < rightAlpha α t ∧ leftAlpha α t + 1 ≤ j.val - i.val)
  | .inr (t, j) => t.val + 1 < k ∧ rightAlpha α t ≤ j.val

/-- Perfect matchings of a graph restricted by explicit vertex masks. -/
def Matchings {B W : Type*} (E : B → W → Prop) (PB : B → Prop) (PW : W → Prop) :=
  {M : {b // PB b} ≃ {w // PW w} // ∀ b, E b.val (M b).val}

abbrev SplitMatchings {k n : Nat} (α : Fin (k + 1) → Nat) :=
  Matchings (@edge k n) (splitBlack α) (splitWhite α)

abbrev RetainedMatchings {k n : Nat} (α : Fin (k + 1) → Nat) :=
  Matchings (@edge k n) (retainedBlack α) (retainedWhite α)

theorem leftAlpha_first {k : Nat} (α : Fin (k + 1) → Nat) (t : Fin k)
    (ht : t.val = 0) : leftAlpha α t = firstAlpha α := by
  unfold leftAlpha firstAlpha
  congr 1
  exact Fin.ext ht

theorem rightAlpha_last {k : Nat} (α : Fin (k + 1) → Nat) (t : Fin k)
    (ht : t.val + 1 = k) : rightAlpha α t = lastAlpha α := by
  unfold rightAlpha lastAlpha
  congr 1
  exact Fin.ext ht

/-- The explicit cap and rectangle masks give exactly the stated upper-cell table. -/
theorem peeledBlack_iff_retained {k n : Nat} (hk : 2 ≤ k)
    (α : Fin (k + 1) → Nat) (b : Black k n) :
    peeledBlack α b ↔ retainedBlack α b := by
  rcases b with ⟨t, i, j⟩
  have ht := t.isLt
  by_cases h0 : t.val = 0
  · have ha := leftAlpha_first α t h0
    have hn : t.val + 1 ≠ k := by omega
    simp only [peeledBlack, cappedBlack, redBlack, retainedBlack, ha]
    omega
  · by_cases hl : t.val + 1 = k
    · have ha := rightAlpha_last α t hl
      simp only [peeledBlack, cappedBlack, redBlack, retainedBlack, ha]
      omega
    · simp only [peeledBlack, cappedBlack, redBlack, retainedBlack]
      omega

/-- The explicit cap and rectangle masks give exactly the stated lower-cell table. -/
theorem peeledWhite_iff_retained {k n : Nat} (hk : 2 ≤ k)
    (α : Fin (k + 1) → Nat) (w : White k n) :
    peeledWhite α w ↔ retainedWhite α w := by
  cases w with
  | inr s => simp [peeledWhite, cappedWhite, redWhite, retainedWhite]
  | inl b =>
    rcases b with ⟨t, i, j⟩
    have ht := t.isLt
    by_cases h0 : t.val = 0
    · have ha := leftAlpha_first α t h0
      have hn : t.val + 1 ≠ k := by omega
      simp only [peeledWhite, cappedWhite, redWhite, retainedWhite, ha]
      omega
    · by_cases hl : t.val + 1 = k
      · have ha := rightAlpha_last α t hl
        simp only [peeledWhite, cappedWhite, redWhite, retainedWhite, ha]
        omega
      · simp only [peeledWhite, cappedWhite, redWhite, retainedWhite]
        omega

end FanIdentity.Full
