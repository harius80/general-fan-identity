import Lean.Elab.Tactic.Omega

/-!
# Coefficient identities for panel cancellation

This file checks the doubled exponent identities in the panel-cancellation
lemma of `general-fan-identity.tex`.  All coefficients are integers: the factor
two clears the square roots in the triangle products and cap terms.

These theorems check each individual seed-variable exponent, for all admissible
indices. They do not by themselves prove that the displayed indicator formulas
are the exponents of the geometric products, or assemble those products into
the complete partition-function normalization.
-/

namespace FanIdentity.PanelCancellation

/-- An integer-valued indicator. -/
def ind (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- The exponent subtracted by the reference matching product. -/
def referenceExponent (n i j : Nat) : Int :=
  ind (i < j ∧ j < n) + ind (0 < i ∧ i < j)

/-- Twice the triangle-product exponent after the left cap is removed. -/
def leftTriangleTwice (n i j a : Nat) : Int :=
  (1 + ind (j < n)) *
    (ind (i < j ∧ j - i ≤ a) + ind (0 < i ∧ j - i < a))

/-- The exponent added by the inverse left forced-edge product. -/
def leftForcedExponent (n i j a : Nat) : Int :=
  ind (0 < i ∧ j < n ∧ a ≤ j - i) +
    ind (0 < i ∧ i < j ∧ a < j - i)

/-- Twice the exponent in the stated left boundary product.

The condition `i + a = n` denotes the cap variable `x(n-a,n)`, without
introducing a second truncated subtraction into the formula.
-/
def leftBoundaryTwice (n i j a : Nat) : Int :=
  ind (i = n ∧ j = n) - ind (i + a = n ∧ j = n) +
    2 * ind (i = j ∧ 1 ≤ j ∧ j < n) -
    2 * ind (i = 0 ∧ a < j ∧ j < n)

/-- Twice the triangle-product exponent of a full middle panel. -/
def middleTriangleTwice (n i j : Nat) : Int :=
  (1 + ind (j < n)) * (ind (i < j) + ind (0 < i))

/-- Twice the exponent in the stated middle boundary product. -/
def middleBoundaryTwice (n i j : Nat) : Int :=
  ind (i = 0 ∧ j = n) + ind (i = n ∧ j = n) +
    2 * ind (i = j ∧ 1 ≤ j ∧ j < n)

/-- Twice the triangle-product exponent after the right cap is removed. -/
def rightTriangleTwice (n i j r : Nat) : Int :=
  (1 + ind (j < n)) *
    (ind (i < j ∧ i < r) + ind (0 < i ∧ i ≤ r))

/-- The exponent added by the inverse right forced-edge product. -/
def rightForcedExponent (n i j r : Nat) : Int :=
  ind (r ≤ i ∧ i < j ∧ j < n) + ind (r < i ∧ i < j)

/-- Twice the exponent in the stated right boundary product. -/
def rightBoundaryTwice (n i j r : Nat) : Int :=
  ind (i = 0 ∧ j = n) - ind (i = r ∧ j = n) +
    2 * ind (i = j ∧ 1 ≤ j ∧ j ≤ r)

set_option maxHeartbeats 4000000 in
/-- General left-panel cancellation, including the origin and top row. -/
theorem left_panel_cancellation
    (n i j a : Nat) (hij : i ≤ j) (hjn : j ≤ n)
    (ha : 1 ≤ a) (han : a < n) :
    leftTriangleTwice n i j a - 2 * referenceExponent n i j +
      2 * leftForcedExponent n i j a = leftBoundaryTwice n i j a := by
  unfold leftTriangleTwice referenceExponent leftForcedExponent leftBoundaryTwice ind
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
/-- General middle-panel cancellation, including both boundary endpoints. -/
theorem middle_panel_cancellation
    (n i j : Nat) (hn : 1 ≤ n) (hij : i ≤ j) (hjn : j ≤ n) :
    middleTriangleTwice n i j - 2 * referenceExponent n i j =
      middleBoundaryTwice n i j := by
  unfold middleTriangleTwice referenceExponent middleBoundaryTwice ind
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
/-- General right-panel cancellation, including the cap and top row. -/
theorem right_panel_cancellation
    (n i j r : Nat) (hij : i ≤ j) (hjn : j ≤ n)
    (hr : 1 ≤ r) (hrn : r < n) :
    rightTriangleTwice n i j r - 2 * referenceExponent n i j +
      2 * rightForcedExponent n i j r = rightBoundaryTwice n i j r := by
  unfold rightTriangleTwice referenceExponent rightForcedExponent rightBoundaryTwice ind
  repeat' first | omega | split

/-- The left cap convention agrees with the manuscript's `n-a` index. -/
theorem left_cap_index (n i a : Nat) (ha : a ≤ n) :
    i + a = n ↔ i = n - a := by
  omega

/-!
## Retained-cell coordinate tests

The two non-apex coordinates of `[i,j]` are `(j-i,i)`.  The three
vertices of an upper triangle are `[i,j]`, `[i,j+1]`, `[i+1,j+1]`;
those of a lower triangle are `[i,j]`, `[i+1,j]`, `[i+1,j+1]`.
The following predicates list the inequalities at those three vertices.
For a middle panel the same alternative must hold on the entire triangle.
-/

def upperFirstGE (i j a : Nat) : Prop :=
  a ≤ j - i ∧ a ≤ j + 1 - i ∧ a ≤ (j + 1) - (i + 1)

def upperFirstLE (i j a : Nat) : Prop :=
  j - i ≤ a ∧ j + 1 - i ≤ a ∧ (j + 1) - (i + 1) ≤ a

def upperSecondGE (i b : Nat) : Prop := b ≤ i ∧ b ≤ i ∧ b ≤ i + 1

def upperSecondLE (i b : Nat) : Prop := i ≤ b ∧ i ≤ b ∧ i + 1 ≤ b

def lowerFirstGE (i j a : Nat) : Prop :=
  a ≤ j - i ∧ a ≤ j - (i + 1) ∧ a ≤ (j + 1) - (i + 1)

def lowerFirstLE (i j a : Nat) : Prop :=
  j - i ≤ a ∧ j - (i + 1) ≤ a ∧ (j + 1) - (i + 1) ≤ a

def lowerSecondGE (i b : Nat) : Prop := b ≤ i ∧ b ≤ i + 1 ∧ b ≤ i + 1

def lowerSecondLE (i b : Nat) : Prop := i ≤ b ∧ i + 1 ≤ b ∧ i + 1 ≤ b

/-- First-panel upper cells: `i ≥ b` and `j-i < a`. -/
theorem first_panel_upper_cells (i j a b : Nat) (hij : i ≤ j) :
    (upperFirstLE i j a ∧ upperSecondGE i b) ↔
      (b ≤ i ∧ j - i < a) := by
  unfold upperFirstLE upperSecondGE
  omega

/-- First-panel lower cells: `i ≥ b` and `j-i ≤ a`. -/
theorem first_panel_lower_cells (i j a b : Nat) (hij : i < j) :
    (lowerFirstLE i j a ∧ lowerSecondGE i b) ↔
      (b ≤ i ∧ j - i ≤ a) := by
  unfold lowerFirstLE lowerSecondGE
  omega

/-- Middle-panel upper cells: one coordinate threshold holds on all vertices. -/
theorem middle_panel_upper_cells (i j a b : Nat) (hij : i ≤ j) :
    (upperFirstGE i j a ∨ upperSecondGE i b) ↔
      (a ≤ j - i ∨ b ≤ i) := by
  unfold upperFirstGE upperSecondGE
  omega

/-- Middle-panel lower cells: the first threshold is shifted by one. -/
theorem middle_panel_lower_cells (i j a b : Nat) (hij : i < j) :
    (lowerFirstGE i j a ∨ lowerSecondGE i b) ↔
      (a + 1 ≤ j - i ∨ b ≤ i) := by
  unfold lowerFirstGE lowerSecondGE
  omega

/-- Last-panel upper cells: `i < b` and `j-i ≥ a`. -/
theorem last_panel_upper_cells (i j a b : Nat) (hij : i ≤ j) :
    (upperFirstGE i j a ∧ upperSecondLE i b) ↔
      (i < b ∧ a ≤ j - i) := by
  unfold upperFirstGE upperSecondLE
  omega

/-- Last-panel lower cells: `i < b` and `j-i ≥ a+1`. -/
theorem last_panel_lower_cells (i j a b : Nat) (hij : i < j) :
    (lowerFirstGE i j a ∧ lowerSecondLE i b) ↔
      (i < b ∧ a + 1 ≤ j - i) := by
  unfold lowerFirstGE lowerSecondLE
  omega

end FanIdentity.PanelCancellation
