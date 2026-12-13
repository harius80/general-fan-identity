import FanIdentity.Full.Peeling
import FanIdentity.Gauge

/-! Actual raw edge weights, triangle potentials, seam potentials, and symmetric
lozenge/singleton weights on the concrete fan graph. -/

noncomputable section
namespace FanIdentity.Full
open scoped BigOperators

variable {k n : Nat}

/-- Heights on panel vertices, including their boundary endpoints. -/
abbrev PanelHeights (k : Nat) := Fin k → Nat → Nat → ℝ

/-- Two presentations of a shared seam carry the same height. -/
def SeamCompatible (H : PanelHeights k) : Prop :=
  ∀ s t : Fin k, t.val = s.val + 1 → ∀ j, H s j j = H t 0 j

/-- Logarithm of the inverse product of shared-side variables. Connector edges
have raw logarithmic weight zero. Values on nonedges are irrelevant. -/
def rawEdgeScore (H : PanelHeights k) : Black k n → White k n → ℝ
  | (t, i, j), .inl (_, r, l) =>
    if l.val = j.val + 1 then -(H t i.val (j.val+1) + H t (i.val+1) (j.val+1))
    else if r = i then -(H t i.val j.val + H t (i.val+1) (j.val+1))
    else -(H t i.val j.val + H t i.val (j.val+1))
  | _, .inr _ => 0

/-- Half the sum of the red-side endpoint heights of an upper triangle. -/
def blackPotential (H : PanelHeights k) : Black k n → ℝ
  | (t, i, j) => (H t i.val (j.val+1) + H t (i.val+1) (j.val+1)) / 2

/-- Lower-triangle potential, or minus the upper seam endpoint height at a
connector. Its index is one less than the endpoint index in the paper. -/
def whitePotential (H : PanelHeights k) : White k n → ℝ
  | .inl (t, i, j) => (H t i.val j.val + H t (i.val+1) j.val) / 2
  | .inr (t, j) => -H t (j.val+1) (j.val+1)

/-- The stated zero red weight, half-rhombus nonred weights, and left/right
singleton seam weights. This is defined independently of the gauge formula. -/
def symmetricEdgeScore (H : PanelHeights k) : Black k n → White k n → ℝ
  | (t, i, j), .inl (_, r, l) =>
    if l.val = j.val + 1 then 0
    else if r = i then
      (H t i.val (j.val+1) + H t (i.val+1) j.val -
        H t i.val j.val - H t (i.val+1) (j.val+1)) / 2
    else
      (H t r.val j.val + H t (i.val+1) (j.val+1) -
        H t i.val j.val - H t i.val (j.val+1)) / 2
  | (t, _, _), .inr (s, l) =>
    if t = s then (H t l.val (l.val+1) - H t (l.val+1) (l.val+1)) / 2
    else (H t 1 (l.val+1) - H t 0 (l.val+1)) / 2

/-- The local gauge holds on every actual graph edge, including both sides of
every seam. No geometric edge identity is supplied as a hypothesis. -/
theorem actual_edge_gauge (H : PanelHeights k) (hH : SeamCompatible H)
    {b : Black k n} {w : White k n} (he : edge b w) :
    symmetricEdgeScore H b w =
      rawEdgeScore H b w + blackPotential H b + whitePotential H w := by
  rcases b with ⟨t, i, j⟩
  cases w with
  | inl d =>
    rcases d with ⟨s, r, l⟩
    obtain ⟨ht, he⟩ := he
    subst s
    rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hir : r = i := Fin.ext hi
      have hjl : l = j := Fin.ext hj
      subst r
      subst l
      have hh : j.val ≠ j.val + 1 := by omega
      simp only [symmetricEdgeScore, rawEdgeScore, blackPotential, whitePotential,
        if_neg hh, ite_true]
      ring
    · have hjl : l = j := Fin.ext hj
      subst l
      have hh : j.val ≠ j.val + 1 := by omega
      have hir : r ≠ i := by intro h; have := congrArg Fin.val h; omega
      simp only [symmetricEdgeScore, rawEdgeScore, blackPotential, whitePotential,
        if_neg hh, if_neg hir, hi]
      ring
    · have hir : r = i := Fin.ext hi
      subst r
      simp only [symmetricEdgeScore, rawEdgeScore, blackPotential, whitePotential,
        hj, ite_true]
      ring
  | inr c =>
    rcases c with ⟨s, l⟩
    rcases he with ⟨ht, hi, hj⟩ | ⟨ht, hi, hj⟩
    · subst s
      have hir : i = l := Fin.ext hi
      have hjl : j = l := Fin.ext hj
      subst i
      subst j
      simp only [symmetricEdgeScore, rawEdgeScore, blackPotential, whitePotential,
        ite_true]
      ring
    · have hts : t ≠ s := by intro h; have := congrArg Fin.val h; omega
      have ha := hH s t ht (l.val+1)
      simp only [symmetricEdgeScore, rawEdgeScore, blackPotential, whitePotential,
        if_neg hts, hi, hj, ha, zero_add]
      ring

/-- The sum of the actual retained triangle potentials minus the retained
seam endpoint heights. It is independent of the chosen matching. -/
def retainedPotentialTotal (α : Fin (k+1) → Nat) (H : PanelHeights k) : ℝ := by
  classical
  exact (∑ b : {b : Black k n // retainedBlack α b}, blackPotential H b.val) +
    ∑ w : {w : White k n // retainedWhite α w}, whitePotential H w.val

/-- Exact symmetric-score formula for the concrete kinked graph. -/
theorem retained_matching_gauge (α : Fin (k+1) → Nat)
    (H : PanelHeights k) (hH : SeamCompatible H) (M : RetainedMatchings (n := n) α) :
    matchingScore (symmetricEdgeScore H) M = matchingScore (rawEdgeScore H) M +
      retainedPotentialTotal (n := n) α H := by
  classical
  have hg := Gauge.matchingScore_gauge
    (fun (b : {b // retainedBlack α b}) (w : {w // retainedWhite α w}) =>
      rawEdgeScore H b.val w.val)
    (fun b => blackPotential H b.val) (fun w => whitePotential H w.val) M.val
  calc
    _ = Gauge.matchingScore
      (Gauge.gaugeWeight (fun b w => rawEdgeScore H b.val w.val)
        (fun b => blackPotential H b.val) (fun w => whitePotential H w.val)) M.val := by
      apply Finset.sum_congr rfl
      intro b hb
      exact actual_edge_gauge H hH (M.property b)
    _ = _ := hg

end FanIdentity.Full
