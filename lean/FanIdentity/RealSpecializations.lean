import FanIdentity.Plucker
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.GrindInstances

/-!
# Real-valued specializations of the checked algebra

These results explicitly instantiate the core algebraic statements over the
real numbers. They verify the rank-two identity, one octahedron update, and its
gauges. They do not assert the general fan matching formula.
-/

namespace FanIdentity

/-- The rank-two Plücker relation, written with real coordinates. -/
theorem real_rankTwoPlucker (a b c d : Fin 2 → ℝ) :
    (a 0 * c 1 - a 1 * c 0) * (b 0 * d 1 - b 1 * d 0) =
      (a 0 * b 1 - a 1 * b 0) * (c 0 * d 1 - c 1 * d 0) +
        (a 0 * d 1 - a 1 * d 0) * (b 0 * c 1 - b 1 * c 0) :=
  rankTwoPlucker a b c d

/-- A real multiplicative gauge preserves a single positive recurrence. -/
theorem real_positive_gauge_preservation
    (x y a b c d gx gy ga gb gc gd : ℝ)
    (h : x * y = a * b + c * d)
    (hab : gx * gy = ga * gb) (hcd : gx * gy = gc * gd) :
    (gx * x) * (gy * y) = (ga * a) * (gb * b) + (gc * c) * (gd * d) :=
  positive_gauge_preservation x y a b c d gx gy ga gb gc gd h hab hcd

/-- Strictly positive real input gives strictly positive real output. -/
theorem real_positiveUpdate_positive
    {old a b c d : ℝ} (hold : 0 < old) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < positiveUpdate old a b c d :=
  positiveUpdate_positive hold ha hb hc hd

/-- The real update solves the positive octahedron equation. -/
theorem real_positiveUpdate_equation
    (old a b c d : ℝ) (hold : old ≠ 0) :
    positiveUpdate old a b c d * old = a * b + c * d :=
  positiveUpdate_equation old a b c d hold

/-- The solution is unique when the old real coordinate is nonzero. -/
theorem real_positiveUpdate_unique
    (old a b c d x : ℝ) (hold : old ≠ 0)
    (hx : x * old = a * b + c * d) :
    x = positiveUpdate old a b c d :=
  positiveUpdate_unique old a b c d x hold hx

/-- Reversing the real update recovers the old value. -/
theorem real_positiveUpdate_involutive
    (old a b c d : ℝ) (hsum : a * b + c * d ≠ 0) :
    positiveUpdate (positiveUpdate old a b c d) a b c d = old :=
  positiveUpdate_involutive old a b c d hsum

/-- The real max-plus update solves the tropical octahedron equation. -/
theorem real_tropicalUpdate_equation (old a b c d : ℝ) :
    tropicalUpdate old a b c d + old = max (a + b) (c + d) :=
  tropicalUpdate_equation old a b c d

/-- The real max-plus update is an involution. -/
theorem real_tropicalUpdate_involutive (old a b c d : ℝ) :
    tropicalUpdate (tropicalUpdate old a b c d) a b c d = old :=
  tropicalUpdate_involutive old a b c d

/-- Real additive gauges with equal opposite sums preserve the recurrence. -/
theorem real_tropical_gauge_preservation
    (x y a b c d sx sy sa sb sc sd : ℝ)
    (h : x + y = max (a + b) (c + d))
    (hab : sx + sy = sa + sb) (hcd : sx + sy = sc + sd) :
    (x + sx) + (y + sy) = max ((a + sa) + (b + sb)) ((c + sc) + (d + sd)) := by
  grind

end FanIdentity
