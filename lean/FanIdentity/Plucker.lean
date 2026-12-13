import Lean

/-!
# Checked algebraic components of the general fan proof

These results verify the rank-two determinant identity and the algebra of one
octahedron update. They do not identify the paper's stacked flag determinants
with two-dimensional determinants, prove a path/matching bijection, or prove
the general fan identity. Those are separate formalization obligations.
-/

namespace FanIdentity

section RankTwo

variable {R : Type} [Lean.Grind.CommRing R]

/-- The determinant of two column vectors in `R²`. -/
def bracket2 (u v : Fin 2 → R) : R := u 0 * v 1 - u 1 * v 0

/-- The rank-two Plücker relation, with the crossing pairing on the left. -/
theorem rankTwoPlucker (a b c d : Fin 2 → R) :
    bracket2 a c * bracket2 b d =
      bracket2 a b * bracket2 c d + bracket2 a d * bracket2 b c := by
  unfold bracket2
  grind

/-- Rescaling each of the four vectors rescales every product in the
Plücker relation by the same four-factor product. In particular this checks
the algebra of the frame-order sign correction. -/
theorem plucker_pairFactors
    (p01 p02 p03 p12 p13 p23 r0 r1 r2 r3 : R)
    (h : p02 * p13 = p01 * p23 + p03 * p12) :
    ((r0 * r2) * p02) * ((r1 * r3) * p13) =
      ((r0 * r1) * p01) * ((r2 * r3) * p23) +
        ((r0 * r3) * p03) * ((r1 * r2) * p12) := by
  calc
    ((r0 * r2) * p02) * ((r1 * r3) * p13) =
        (r0 * r1 * r2 * r3) * (p02 * p13) := by grind
    _ = (r0 * r1 * r2 * r3) * (p01 * p23 + p03 * p12) := by rw [h]
    _ = _ := by grind

/-- A multiplicative gauge preserves an octahedron equation if the three
opposite-pair products of gauge factors agree. -/
theorem positive_gauge_preservation
    (x y a b c d gx gy ga gb gc gd : R)
    (h : x * y = a * b + c * d)
    (hab : gx * gy = ga * gb) (hcd : gx * gy = gc * gd) :
    (gx * x) * (gy * y) = (ga * a) * (gb * b) + (gc * c) * (gd * d) := by
  calc
    (gx * x) * (gy * y) = (gx * gy) * (x * y) := by grind
    _ = (gx * gy) * (a * b + c * d) := by rw [h]
    _ = (gx * gy) * (a * b) + (gx * gy) * (c * d) := by grind
    _ = (ga * gb) * (a * b) + (gc * gd) * (c * d) := by grind
    _ = _ := by grind

end RankTwo

section PositiveUpdates

variable {R : Type} [Lean.Grind.Field R]

/-- One solved positive octahedron update. -/
def positiveUpdate (old a b c d : R) : R := (a * b + c * d) / old

theorem positiveUpdate_positive [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {old a b c d : R} (hold : 0 < old) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < positiveUpdate old a b c d := by
  have hab : 0 < a * b := Lean.Grind.OrderedRing.mul_pos ha hb
  have hcd : 0 < c * d := Lean.Grind.OrderedRing.mul_pos hc hd
  have hsum : 0 < a * b + c * d := by grind
  have hi : 0 < old⁻¹ := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr hold
  unfold positiveUpdate
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.OrderedRing.mul_pos hsum hi

theorem positiveUpdate_equation
    (old a b c d : R) (hold : old ≠ 0) :
    positiveUpdate old a b c d * old = a * b + c * d := by
  unfold positiveUpdate
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have hi := Lean.Grind.Field.inv_mul_cancel hold
  grind

theorem positiveUpdate_unique
    (old a b c d x : R) (hold : old ≠ 0)
    (hx : x * old = a * b + c * d) :
    x = positiveUpdate old a b c d := by
  have hi := Lean.Grind.Field.inv_mul_cancel hold
  unfold positiveUpdate
  rw [Lean.Grind.Field.div_eq_mul_inv]
  grind

/-- Reversal of a positive octahedron update uses the same formula. -/
theorem positiveUpdate_involutive
    (old a b c d : R) (hsum : a * b + c * d ≠ 0) :
    positiveUpdate (positiveUpdate old a b c d) a b c d = old := by
  unfold positiveUpdate
  simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul,
    Lean.Grind.Field.inv_inv]
  have hi := Lean.Grind.Field.mul_inv_cancel hsum
  grind

end PositiveUpdates

section TropicalUpdates

variable {R : Type} [Lean.Grind.CommRing R] [Max R]

/-- One solved max-plus octahedron update. -/
def tropicalUpdate (old a b c d : R) : R := max (a + b) (c + d) - old

theorem tropicalUpdate_equation (old a b c d : R) :
    tropicalUpdate old a b c d + old = max (a + b) (c + d) := by
  unfold tropicalUpdate
  grind

/-- Reversing the sweep still uses a maximum. -/
theorem tropicalUpdate_involutive (old a b c d : R) :
    tropicalUpdate (tropicalUpdate old a b c d) a b c d = old := by
  unfold tropicalUpdate
  grind

end TropicalUpdates

/-- The additive gauge lemma on integer heights, where Lean core supplies
the ordered maximum. This statement does not claim a checked real instance. -/
theorem tropical_gauge_preservation
    (x y a b c d sx sy sa sb sc sd : Int)
    (h : x + y = max (a + b) (c + d))
    (hab : sx + sy = sa + sb) (hcd : sx + sy = sc + sd) :
    (x + sx) + (y + sy) = max ((a + sa) + (b + sb)) ((c + sc) + (d + sd)) := by
  omega

end FanIdentity
