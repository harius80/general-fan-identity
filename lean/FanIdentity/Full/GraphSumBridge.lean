import FanIdentity.Full.GraphWeights
import FanIdentity.Full.PanelWeights
import FanIdentity.Full.RedCancellation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! Translate actual graph vertex sums into the explicit finite panel sums
used by the coefficient normalization. -/
noncomputable section
namespace FanIdentity.Full
open scoped BigOperators
open PanelIncidence
attribute [local instance] Classical.propDecidable

variable {k n : Nat} {α : Fin (k+1) → Nat}

theorem masked_sum {A R : Type*} [Fintype A] [AddCommMonoid R]
    (P : A → Prop) (f : A → R) :
    (∑ a : {a // P a}, f a.val) = ∑ a, if P a then f a else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) f]
  exact Finset.sum_filter _ _

theorem black_masked_sum {R : Type*} [AddCommMonoid R]
    (P : Fin k → Nat → Nat → Prop) (f : Fin k → Nat → Nat → R) :
    (∑ b : {b : Black k n // P b.1 b.2.1.val b.2.2.val},
      f b.val.1 b.val.2.1.val b.val.2.2.val) =
    ∑ t : Fin k, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if P t i j then f t i j else 0 := by
  rw [masked_sum (fun b : Black k n => P b.1 b.2.1.val b.2.2.val)
    (fun b : Black k n => f b.1 b.2.1.val b.2.2.val)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n,
    if P t i j.val then f t i j.val else 0) n]
  apply Finset.sum_congr rfl
  intro i hi
  exact Fin.sum_univ_eq_sum_range (fun j => if P t i j then f t i j else 0) n

/-- Natural-coordinate version of the retained upper-cell predicate. -/
def upperRetained (α : Fin (k+1) → Nat) (t : Fin k) (i j : Nat) : Prop :=
  i ≤ j ∧
    (t.val = 0 → rightAlpha α t ≤ i ∧ j-i < leftAlpha α t) ∧
    (0 < t.val ∧ t.val+1 < k → leftAlpha α t ≤ j-i ∨ rightAlpha α t ≤ i) ∧
    (t.val+1 = k → i < rightAlpha α t ∧ leftAlpha α t ≤ j-i)

/-- Natural-coordinate version of the retained lower-cell predicate. -/
def lowerRetained (α : Fin (k+1) → Nat) (t : Fin k) (i j : Nat) : Prop :=
  i < j ∧
    (t.val = 0 → rightAlpha α t ≤ i ∧ j-i ≤ leftAlpha α t) ∧
    (0 < t.val ∧ t.val+1 < k → leftAlpha α t+1 ≤ j-i ∨ rightAlpha α t ≤ i) ∧
    (t.val+1 = k → i < rightAlpha α t ∧ leftAlpha α t+1 ≤ j-i)

/-- Retained seam connectors in natural coordinates. -/
def connectorRetained (α : Fin (k+1) → Nat) (t : Fin k) (j : Nat) : Prop :=
  t.val+1 < k ∧ rightAlpha α t ≤ j

theorem upper_potential_sum (α : Fin (k+1) → Nat) (H : PanelHeights k) :
    (∑ b : {b : Black k n // retainedBlack α b}, blackPotential H b.val) =
    ∑ t : Fin k,
      (endpointWeight n 0 1 (upperRetained α t) (H t) +
       endpointWeight n 1 1 (upperRetained α t) (H t)) / 2 := by
  change (∑ b : {b : Black k n // upperRetained α b.1 b.2.1.val b.2.2.val},
    (H b.val.1 b.val.2.1.val (b.val.2.2.val+1) +
      H b.val.1 (b.val.2.1.val+1) (b.val.2.2.val+1)) / 2) = _
  rw [black_masked_sum (upperRetained α)
    (fun t i j => (H t i (j+1) + H t (i+1) (j+1)) / 2)]
  apply Finset.sum_congr rfl
  intro t ht
  unfold endpointWeight
  simp only [Nat.add_zero, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : upperRetained α t i j <;> simp [hp]

theorem white_masked_sum {R : Type*} [AddCommMonoid R]
    (P : Fin k → Nat → Nat → Prop) (Q : Fin k → Nat → Prop)
    (f : Fin k → Nat → Nat → R) (g : Fin k → Nat → R) :
    (∑ w : {w : White k n // match w with
      | .inl (t,i,j) => P t i.val j.val
      | .inr (t,j) => Q t j.val},
      match w.val with
      | .inl (t,i,j) => f t i.val j.val
      | .inr (t,j) => g t j.val) =
    (∑ t : Fin k, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if P t i j then f t i j else 0) +
    ∑ t : Fin k, ∑ j ∈ Finset.range n, if Q t j then g t j else 0 := by
  let pw : White k n → Prop := fun w => match w with
    | .inl (t,i,j) => P t i.val j.val
    | .inr (t,j) => Q t j.val
  let fw : White k n → R := fun w => match w with
    | .inl (t,i,j) => f t i.val j.val
    | .inr (t,j) => g t j.val
  calc
    _ = ∑ w : White k n, if pw w then fw w else 0 := masked_sum pw fw
    _ = _ := by
      rw [Fintype.sum_sum_type]
      congr 1
      · exact (masked_sum (fun b : Black k n => P b.1 b.2.1.val b.2.2.val)
          (fun b : Black k n => f b.1 b.2.1.val b.2.2.val)).symm.trans
          (black_masked_sum (n := n) P f)
      · simp only [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t ht
        exact Fin.sum_univ_eq_sum_range (fun j => if Q t j then g t j else 0) n

theorem lower_connector_potential_sum (α : Fin (k+1) → Nat) (H : PanelHeights k) :
    (∑ w : {w : White k n // retainedWhite α w}, whitePotential H w.val) =
    (∑ t : Fin k,
      (endpointWeight n 0 0 (lowerRetained α t) (H t) +
       endpointWeight n 1 0 (lowerRetained α t) (H t)) / 2) -
    ∑ t : Fin k, ∑ j ∈ Finset.range n,
      if connectorRetained α t j then H t (j+1) (j+1) else 0 := by
  change (∑ w : {w : White k n // match w with
    | .inl (t,i,j) => lowerRetained α t i.val j.val
    | .inr (t,j) => connectorRetained α t j.val},
    match w.val with
    | .inl (t,i,j) => (H t i.val j.val + H t (i.val+1) j.val) / 2
    | .inr (t,j) => -H t (j.val+1) (j.val+1)) = _
  rw [white_masked_sum (lowerRetained α) (connectorRetained α)
    (fun t i j => (H t i j + H t (i+1) j) / 2) (fun t j => -H t (j+1) (j+1))]
  have hneg (p : Prop) (x : ℝ) : (if p then -x else 0) = -(if p then x else 0) := by
    by_cases hp : p <;> simp [hp]
  simp only [hneg, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  unfold endpointWeight
  simp only [Nat.add_zero, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : lowerRetained α t i j <;> simp [hp]

/-- The actual vertex gauge is exactly the geometric endpoint sum, including
one subtraction for each surviving connector, with the correct j+1 shift. -/
theorem retainedPotentialTotal_eq_panel_sum (α : Fin (k+1) → Nat) (H : PanelHeights k) :
    retainedPotentialTotal (n := n) α H =
      (∑ t : Fin k, triangleWeight n (upperRetained α t) (lowerRetained α t) (H t)) -
      ∑ t : Fin k, ∑ j ∈ Finset.range n,
        if connectorRetained α t j then H t (j+1) (j+1) else 0 := by
  unfold retainedPotentialTotal
  rw [upper_potential_sum, lower_connector_potential_sum]
  rw [← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  unfold triangleWeight
  ring


/-- Scores of the three types of forced edge, indexed by the lower triangle. -/
def forcedLowerScore (α : Fin (k+1) → Nat) (H : PanelHeights k)
    (t : Fin k) (i j : Nat) : ℝ :=
  if t.val = 0 ∧ firstAlpha α < j-i then -(H t (i+1) j + H t (i+1) (j+1))
  else if t.val+1 = k ∧ lastAlpha α ≤ i then -(H t i j + H t (i+1) (j+1))
  else -(H t i j + H t (i+1) j)

def forcedWhiteScore (α : Fin (k+1) → Nat) (H : PanelHeights k) : White k n → ℝ
  | .inl (t,i,j) => forcedLowerScore α H t i.val j.val
  | .inr (_,_) => 0

theorem forced_pair_score (hk : 2 ≤ k) (α : Fin (k+1) → Nat) (H : PanelHeights k)
    (b : RemovedBlack (n := n) α) (w : RemovedWhite (n := n) α)
    (h : forcedPair α b.val w.val) :
    rawEdgeScore H b.val w.val = forcedWhiteScore α H w.val := by
  rcases b with ⟨⟨t,i,j⟩, hb⟩
  rcases w with ⟨w, hw⟩
  cases w with
  | inr c => exact False.elim h
  | inl d =>
    rcases d with ⟨s,r,l⟩
    obtain ⟨ht,h⟩ := h
    subst s
    have hij : i.val ≤ j.val := hb.1.1
    rcases h with ⟨h0,hcap,hi,hj⟩ | ⟨hlast,hcap,hi,hj⟩ | ⟨hu,hδ,hi,hj⟩
    · subst l
      have hh : j.val ≠ j.val+1 := by omega
      have hir : r ≠ i := by intro h; have := congrArg Fin.val h; omega
      have hleft : t.val = 0 ∧ firstAlpha α < j.val-r.val := by omega
      simp only [rawEdgeScore, forcedWhiteScore, forcedLowerScore, if_neg hh,
        if_neg hir, if_pos hleft, hi]
    · subst r
      subst l
      have hh : j.val ≠ j.val+1 := by omega
      have hleft : ¬(t.val = 0 ∧ firstAlpha α < j.val-i.val) := by omega
      have hright : t.val+1=k ∧ lastAlpha α ≤ i.val := ⟨hlast,hcap⟩
      simp only [rawEdgeScore, forcedWhiteScore, forcedLowerScore, if_neg hh,
        ite_true, if_neg hleft, if_pos hright]
    · subst r
      have ha := leftAlpha_first α t
      have hz := rightAlpha_last α t
      have hleft : ¬(t.val = 0 ∧ firstAlpha α < l.val-i.val) := by omega
      have hright : ¬(t.val+1=k ∧ lastAlpha α ≤ i.val) := by omega
      rw [hj] at hleft
      simp only [rawEdgeScore, forcedWhiteScore, forcedLowerScore, hj, ite_true,
        if_neg hleft, if_neg hright]

/-- Reindexing the forced matching by its white endpoints. -/
theorem forcedScore_eq_white_sum (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n) (H : PanelHeights k) :
    forcedScore hk hsum (rawEdgeScore H) =
      ∑ w : RemovedWhite (n := n) α, forcedWhiteScore α H w.val := by
  unfold forcedScore
  calc
    _ = ∑ b : RemovedBlack (n := n) α,
        forcedWhiteScore α H ((removedEquiv hk hsum) b).val := by
      apply Finset.sum_congr rfl
      intro b hb
      exact forced_pair_score hk α H b _ (removedEquiv_pair hk hsum b)
    _ = _ := (removedEquiv hk hsum).sum_comp (fun w => forcedWhiteScore α H w.val)

/-- Natural-coordinate lower cells removed by caps or red rectangles. -/
def lowerRemoved (α : Fin (k+1) → Nat) (t : Fin k) (i j : Nat) : Prop :=
  i < j ∧ ¬((t.val=0 → j-i ≤ firstAlpha α) ∧
    (t.val+1=k → i < lastAlpha α) ∧ ¬(i < rightAlpha α t ∧ j-i ≤ leftAlpha α t))

theorem removedWhite_iff_lower (α : Fin (k+1) → Nat) (w : White k n) :
    (splitWhite α w ∧ ¬peeledWhite α w) ↔
      (match w with | .inl (t,i,j) => lowerRemoved α t i.val j.val | .inr (_,_) => False) := by
  cases w with
  | inr c => simp [splitWhite, peeledWhite, cappedWhite, redWhite]
  | inl d =>
    rcases d with ⟨t,i,j⟩
    simp only [splitWhite, peeledWhite, cappedWhite, redWhite, lowerRemoved]
    tauto

/-- Split the actual forced lower-cell score into the three disjoint regions. -/
theorem forced_lower_score_partition (hk : 2 ≤ k) (α : Fin (k+1) → Nat)
    (H : PanelHeights k) (t : Fin k) (i j : Nat) :
    (if lowerRemoved α t i j then forcedLowerScore α H t i j else 0) =
    (if i < j ∧ t.val=0 ∧ firstAlpha α < j-i then
      -(H t (i+1) j + H t (i+1) (j+1)) else 0) +
    (if i < j ∧ t.val+1=k ∧ lastAlpha α ≤ i then
      -(H t i j + H t (i+1) (j+1)) else 0) +
    (if i < j ∧ i < rightAlpha α t ∧ j-i ≤ leftAlpha α t then
      -(H t i j + H t (i+1) j) else 0) := by
  have ha := leftAlpha_first α t
  have hz := rightAlpha_last α t
  unfold lowerRemoved forcedLowerScore
  split_ifs <;> first | omega | ring

/-- The lower-indexed red edge sum is the same as the upper-indexed rectangle
sum, by the independently proved incidence cancellation. -/
theorem red_lower_score (n a b : Nat) (H : Nat → Nat → ℝ) (hab : a+b ≤ n) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i < j ∧ i < b ∧ j-i ≤ a then -(H i j + H (i+1) j) else 0) =
      redForcedWeight n a b H := by
  have hr := red_triangle_weight n a b H hab
  have hs : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i < j ∧ i < b ∧ j-i ≤ a then -(H i j + H (i+1) j) else 0) =
      -(endpointWeight n 0 0 (fun i j => i < j ∧ i < b ∧ j-i ≤ a) H +
        endpointWeight n 1 0 (fun i j => i < j ∧ i < b ∧ j-i ≤ a) H) := by
    unfold endpointWeight
    simp only [Nat.add_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hp : i < j ∧ i < b ∧ j-i ≤ a
    · simp only [if_pos hp]
    · simp only [if_neg hp, neg_zero, add_zero]
  rw [hs]
  unfold triangleWeight at hr
  unfold redForcedWeight at hr ⊢
  linarith


theorem forcedScore_eq_lower_grid (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n) (H : PanelHeights k) :
    forcedScore hk hsum (rawEdgeScore H) =
      ∑ t : Fin k, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if lowerRemoved α t i j then forcedLowerScore α H t i j else 0 := by
  rw [forcedScore_eq_white_sum]
  let P : White k n → Prop := fun w => match w with
    | .inl (t,i,j) => lowerRemoved α t i.val j.val
    | .inr (_,_) => False
  let e : RemovedWhite (n := n) α ≃ {w // P w} :=
    Equiv.subtypeEquivRight (removedWhite_iff_lower α)
  calc
    _ = ∑ w : {w // P w}, forcedWhiteScore α H w.val :=
      e.sum_comp (fun w => forcedWhiteScore α H w.val)
    _ = _ := by
      have h := white_masked_sum (n := n) (lowerRemoved α) (fun _ _ => False)
        (forcedLowerScore α H) (fun _ _ => (0 : ℝ))
      simpa only [P, forcedWhiteScore, if_false, Finset.sum_const_zero, add_zero] using h

theorem left_lower_score (n a : Nat) (H : Nat → Nat → ℝ) (P : Prop) [Decidable P] :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i < j ∧ P ∧ a < j-i then -(H (i+1) j + H (i+1) (j+1)) else 0) =
    if P then leftForcedWeight n a H else 0 := by
  by_cases hp : P
  · simp only [hp, true_and, if_true]
    unfold leftForcedWeight endpointWeight
    simp only [Nat.add_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : i < j ∧ a < j-i
    · simp only [if_pos h]
    · simp only [if_neg h, neg_zero, add_zero]
  · simp only [hp, false_and, and_false, if_false, Finset.sum_const_zero]

theorem right_lower_score (n a : Nat) (H : Nat → Nat → ℝ) (P : Prop) [Decidable P] :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i < j ∧ P ∧ a ≤ i then -(H i j + H (i+1) (j+1)) else 0) =
    if P then rightForcedWeight n a H else 0 := by
  by_cases hp : P
  · simp only [hp, true_and, if_true]
    unfold rightForcedWeight endpointWeight
    simp only [Nat.add_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : i < j ∧ a ≤ i
    · simp only [if_pos h]
    · simp only [if_neg h, neg_zero, add_zero]
  · simp only [hp, false_and, and_false, if_false, Finset.sum_const_zero]

/-- The forced score in the actual matching bijection is exactly the sum of
the manuscript's left cap, right cap, and red rectangle endpoint scores. -/
theorem forcedScore_eq_panel_sum (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n) (H : PanelHeights k) :
    forcedScore hk hsum (rawEdgeScore H) =
      ∑ t : Fin k,
        ((if t.val=0 then leftForcedWeight n (firstAlpha α) (H t) else 0) +
         (if t.val+1=k then rightForcedWeight n (lastAlpha α) (H t) else 0) +
          redForcedWeight n (leftAlpha α t) (rightAlpha α t) (H t)) := by
  rw [forcedScore_eq_lower_grid]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [forced_lower_score_partition hk]
  simp only [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · exact congrArg₂ (· + ·) (left_lower_score n (firstAlpha α) (H t) (t.val=0))
      (right_lower_score n (lastAlpha α) (H t) (t.val+1=k))
  · exact red_lower_score n (leftAlpha α t) (rightAlpha α t) (H t) (hsum t)

/-- White vertices of the full fan before any source, exit, or cap deletions. -/
def fullWhite : White k n → Prop
  | .inl (_,i,j) => i.val < j.val
  | .inr (t,_) => t.val+1 < k

/-- The reference white-to-black pairing: ordinary D(i,j) pairs with U(i,j),
and every connector pairs with its preceding diagonal port. -/
def referenceBlack : White k n → Black k n
  | .inl d => d
  | .inr (t,j) => (t,j,j)

theorem referenceBlack_edge (w : White k n) : edge (referenceBlack w) w := by
  cases w with
  | inl d => rcases d with ⟨t,i,j⟩; exact ⟨rfl, Or.inl ⟨rfl,rfl⟩⟩
  | inr c => rcases c with ⟨t,j⟩; exact Or.inl ⟨rfl,rfl,rfl⟩

theorem referenceBlack_injective :
    Function.Injective (fun w : {w : White k n // fullWhite w} => referenceBlack w.val) := by
  intro w w' he
  apply Subtype.ext
  rcases w with ⟨w,hw⟩
  rcases w' with ⟨w',hw'⟩
  cases w with
  | inl d =>
    cases w' with
    | inl d' => exact congrArg Sum.inl he
    | inr c =>
      rcases d with ⟨t,i,j⟩
      rcases c with ⟨s,l⟩
      have hi := congrArg (fun b : Black k n => b.2.1.val) he
      have hj := congrArg (fun b : Black k n => b.2.2.val) he
      change i.val < j.val at hw
      dsimp [referenceBlack] at hi hj
      omega
  | inr c =>
    cases w' with
    | inl d' =>
      rcases c with ⟨t,l⟩
      rcases d' with ⟨s,i,j⟩
      have hi := congrArg (fun b : Black k n => b.2.1.val) he
      have hj := congrArg (fun b : Black k n => b.2.2.val) he
      change i.val < j.val at hw'
      dsimp [referenceBlack] at hi hj
      omega
    | inr c' =>
      rcases c with ⟨t,j⟩
      rcases c' with ⟨s,l⟩
      have ht := congrArg (fun b : Black k n => b.1) he
      have hj := congrArg (fun b : Black k n => b.2.1) he
      exact congrArg Sum.inr (Prod.ext ht hj)

def referenceScore (H : PanelHeights k) : ℝ :=
  ∑ w : {w : White k n // fullWhite w}, rawEdgeScore H (referenceBlack w.val) w.val

/-- The actual reference matching has exactly the panel reference endpoint
weight, and its connector edges contribute zero. -/
theorem referenceScore_eq_panel_sum (H : PanelHeights k) :
    referenceScore (n := n) H = ∑ t : Fin k, referenceWeight n (H t) := by
  have hscore (w : White k n) : rawEdgeScore H (referenceBlack w) w =
      (match w with | .inl (t,i,j) => -(H t i.val j.val + H t (i.val+1) (j.val+1))
                    | .inr (_,_) => 0) := by
    cases w with
    | inl d =>
      rcases d with ⟨t,i,j⟩
      have hh : j.val ≠ j.val+1 := by omega
      simp only [rawEdgeScore, referenceBlack, if_neg hh, ite_true]
    | inr c => rfl
  unfold referenceScore
  simp_rw [hscore]
  have hs := white_masked_sum (n := n) (k := k) (fun _ i j => i < j)
    (fun t _ => t.val+1<k)
    (fun t i j => -(H t i j + H t (i+1) (j+1))) (fun _ _ => (0 : ℝ))
  simp only [ite_self, Finset.sum_const_zero, add_zero] at hs
  refine hs.trans ?_
  apply Finset.sum_congr rfl
  intro t ht
  unfold referenceWeight endpointWeight
  simp only [Nat.add_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i<j
  · simp only [if_pos h]
  · simp only [if_neg h, neg_zero, add_zero]

end FanIdentity.Full
