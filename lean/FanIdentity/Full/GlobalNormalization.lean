import FanIdentity.Full.RedCancellation
import FanIdentity.Full.BoundaryPrefixes
import FanIdentity.Full.SeamCancellation

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators
open PanelIncidence

/-- Natural-coordinate forms of the concrete capped graph masks. There are m+2 panels. -/
def cappedUpper (m : Nat) (a : Nat → Nat) (t u v : Nat) : Prop :=
  u ≤ v ∧ (t=0 → v-u < a 0) ∧ (t=m+1 → u < a (m+2))
def cappedLower (m : Nat) (a : Nat → Nat) (t u v : Nat) : Prop :=
  u < v ∧ (t=0 → v-u ≤ a 0) ∧ (t=m+1 → u < a (m+2))
instance (m : Nat) (a : Nat → Nat) (t : Nat) : DecidableRel (cappedUpper m a t) :=
  fun u v ↦ inferInstanceAs (Decidable (u ≤ v ∧ (t=0 → v-u < a 0) ∧ (t=m+1 → u < a (m+2))))
instance (m : Nat) (a : Nat → Nat) (t : Nat) : DecidableRel (cappedLower m a t) :=
  fun u v ↦ inferInstanceAs (Decidable (u < v ∧ (t=0 → v-u ≤ a 0) ∧ (t=m+1 → u < a (m+2))))

def retainedUpper (m : Nat) (a : Nat → Nat) (t u v : Nat) : Prop :=
  cappedUpper m a t u v ∧ ¬redRectangle (a t) (a (t+1)) u v

def retainedLower (m : Nat) (a : Nat → Nat) (t u v : Nat) : Prop :=
  cappedLower m a t u v ∧ ¬(u < v ∧ u < a (t+1) ∧ v-u ≤ a t)
instance (m : Nat) (a : Nat → Nat) (t : Nat) : DecidableRel (retainedUpper m a t) :=
  fun u v ↦ inferInstanceAs (Decidable (cappedUpper m a t u v ∧ ¬redRectangle (a t) (a (t+1)) u v))
instance (m : Nat) (a : Nat → Nat) (t : Nat) : DecidableRel (retainedLower m a t) :=
  fun u v ↦ inferInstanceAs (Decidable (cappedLower m a t u v ∧ ¬(u < v ∧ u < a (t+1) ∧ v-u ≤ a t)))

def capForcedWeight (m n : Nat) (a : Nat → Nat) (H : Nat → Nat → Nat → ℝ) (t : Nat) : ℝ :=
  (if t=0 then leftForcedWeight n (a 0) (H t) else 0) +
  (if t=m+1 then rightForcedWeight n (a (m+2)) (H t) else 0)

def forcedPanelWeight (m n : Nat) (a : Nat → Nat) (H : Nat → Nat → Nat → ℝ) (t : Nat) : ℝ :=
  capForcedWeight m n a H t + redForcedWeight n (a t) (a (t+1)) (H t)

def normalizedPanelWeight (m n : Nat) (a : Nat → Nat) (H : Nat → Nat → Nat → ℝ) (t : Nat) : ℝ :=
  triangleWeight n (retainedUpper m a t) (retainedLower m a t) (H t) +
  referenceWeight n (H t) - forcedPanelWeight m n a H t

theorem normalizedPanelWeight_cancel_red (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (t : Nat) (hab : a t + a (t+1) ≤ n) :
    normalizedPanelWeight m n a H t =
      triangleWeight n (cappedUpper m a t) (cappedLower m a t) (H t) +
      referenceWeight n (H t) - capForcedWeight m n a H t := by
  have h := red_weight_cancellation n (a t) (a (t+1))
    (cappedUpper m a t) (cappedLower m a t) (H t) hab ?_ ?_
  · change triangleWeight n (retainedUpper m a t) (retainedLower m a t) (H t) -
      redForcedWeight n (a t) (a (t+1)) (H t) = _ at h
    unfold normalizedPanelWeight forcedPanelWeight
    linarith
  · intro u v hp
    refine ⟨hp.1, ?_, ?_⟩
    · intro ht; subst t; exact hp.2.2
    · intro ht; subst t; simpa [Nat.add_assoc] using hp.2.1
  · intro u v hp
    refine ⟨hp.1, ?_, ?_⟩
    · intro ht; subst t; exact hp.2.2
    · intro ht; subst t; simpa [Nat.add_assoc] using hp.2.1

theorem normalizedPanelWeight_first (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ)
    (ha : 1 ≤ a 0) (han : a 0 < n) (hab : a 0 + a 1 ≤ n)
    (hL : ∀ j, H 0 0 j = Q 0 j) (hR : ∀ j, H 0 j j = Q 1 j) :
    normalizedPanelWeight m n a H 0 = Q 1 n / 2 - H 0 (n-a 0) n / 2 +
      edgeBelow n (Q 1) - edgeBelow n (Q 0) + edgePrefix n (a 0) (Q 0) := by
  rw [normalizedPanelWeight_cancel_red m n a H 0 hab]
  have hu : cappedUpper m a 0 = (fun u v ↦ u ≤ v ∧ v-u < a 0) := by
    funext u v; simp [cappedUpper]
  have hd : cappedLower m a 0 = (fun u v ↦ u < v ∧ v-u ≤ a 0) := by
    funext u v; simp [cappedLower]
  simp only [hu, hd]
  simp only [capForcedWeight, if_true, show ¬0=m+1 by omega, if_false, add_zero]
  rw [left_panel_weight n (a 0) (H 0) ha han,
    left_boundary_evaluation n (a 0) (H 0) (by omega)]
  simp_rw [hR, hL]
  change (Q 1 n - H 0 (n-a 0) n + 2*edgeBelow n (Q 1) - 2*edgeTail n (a 0) (Q 0)) / 2 = _
  rw [edgeTail_eq n (a 0) (Q 0) han]
  ring

theorem normalizedPanelWeight_middle (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ) (t : Nat)
    (ht : 0 < t) (htm : t < m+1) (hn : 1 ≤ n) (hab : a t+a (t+1) ≤ n)
    (hL : ∀ j, H t 0 j = Q t j) (hR : ∀ j, H t j j = Q (t+1) j) :
    normalizedPanelWeight m n a H t = (Q t n + Q (t+1) n) / 2 + edgeBelow n (Q (t+1)) := by
  rw [normalizedPanelWeight_cancel_red m n a H t hab]
  have hu : cappedUpper m a t = (fun u v ↦ u ≤ v) := by
    funext u v; simp [cappedUpper, show t ≠ 0 by omega, show t ≠ m+1 by omega]
  have hd : cappedLower m a t = (fun u v ↦ u < v) := by
    funext u v; simp [cappedLower, show t ≠ 0 by omega, show t ≠ m+1 by omega]
  simp only [hu, hd]
  simp only [capForcedWeight, show ¬t=0 by omega, show ¬t=m+1 by omega, if_false, add_zero, sub_zero]
  rw [middle_panel_weight n (H t) hn, middle_boundary_evaluation]
  simp_rw [hL, hR]
  change (Q t n + Q (t+1) n + 2*edgeBelow n (Q (t+1))) / 2 = _
  ring

theorem normalizedPanelWeight_last (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ)
    (ha : 1 ≤ a (m+2)) (han : a (m+2) < n) (hab : a (m+1) + a (m+2) ≤ n)
    (hL : ∀ j, H (m+1) 0 j = Q (m+1) j) (hR : ∀ j, H (m+1) j j = Q (m+2) j) :
    normalizedPanelWeight m n a H (m+1) = Q (m+1) n / 2 - H (m+1) (a (m+2)) n / 2 +
      edgePrefix n (a (m+2)) (Q (m+2)) := by
  rw [normalizedPanelWeight_cancel_red m n a H (m+1) (by simpa [Nat.add_assoc] using hab)]
  have hu : cappedUpper m a (m+1) = (fun u v ↦ u ≤ v ∧ u < a (m+2)) := by
    funext u v; simp [cappedUpper]
  have hd : cappedLower m a (m+1) = (fun u v ↦ u < v ∧ u < a (m+2)) := by
    funext u v; simp [cappedLower]
  simp only [hu, hd]
  simp only [capForcedWeight, show ¬m+1=0 by omega, if_false, if_true, zero_add]
  rw [right_panel_weight n (a (m+2)) (H (m+1)) ha han,
    right_boundary_evaluation n (a (m+2)) (H (m+1)) (by omega)]
  simp_rw [hL, hR]
  change (Q (m+1) n - H (m+1) (a (m+2)) n + 2*edgePrefix n (a (m+2)) (Q (m+2))) / 2 = _
  ring

theorem sum_panels_first_middle_last (m : Nat) (f : Nat → ℝ) :
    (∑ t ∈ Finset.range (m+2), f t) =
      f 0 + (∑ t ∈ Finset.range m, f (t+1)) + f (m+1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  ring

/-- Full cap, panel, red-rectangle, and seam normalization. All terms on the
left are the endpoint weights of the specified geometric cells and edges. -/
theorem global_normalization (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ)
    (ha : ∀ t, t ≤ m+2 → 1 ≤ a t ∧ a t < n)
    (hab : ∀ t, t < m+2 → a t + a (t+1) ≤ n)
    (hL : ∀ t, t < m+2 → ∀ j, H t 0 j = Q t j)
    (hR : ∀ t, t < m+2 → ∀ j, H t j j = Q (t+1) j) :
    (H 0 (n-a 0) n + H (m+1) (a (m+2)) n) / 2 +
      (∑ t ∈ Finset.range (m+2), normalizedPanelWeight m n a H t) -
      (∑ t ∈ Finset.range (m+1), edgeSeam n (a (t+1)) (Q (t+1))) =
      Q 0 n + (∑ t ∈ Finset.range (m+2), edgePrefix n (a (t+1)) (Q (t+1))) -
      (edgePrefix n n (Q 0) - edgePrefix n (a 0) (Q 0)) := by
  have hn : 1 ≤ n := by have := ha 0 (by omega); omega
  have h0 := normalizedPanelWeight_first m n a H Q (ha 0 (by omega)).1
    (ha 0 (by omega)).2 (hab 0 (by omega)) (hL 0 (by omega)) (hR 0 (by omega))
  have hlast := normalizedPanelWeight_last m n a H Q (ha (m+2) (by omega)).1
    (ha (m+2) (by omega)).2 (by simpa [Nat.add_assoc] using hab (m+1) (by omega))
    (hL (m+1) (by omega)) (by simpa [Nat.add_assoc] using hR (m+1) (by omega))
  have hmid : (∑ t ∈ Finset.range m, normalizedPanelWeight m n a H (t+1)) =
      ∑ t ∈ Finset.range m, ((Q (t+1) n + Q (t+2) n)/2 + edgeBelow n (Q (t+2))) := by
    apply Finset.sum_congr rfl
    intro t ht
    have htm := Finset.mem_range.mp ht
    simpa [Nat.add_assoc] using normalizedPanelWeight_middle m n a H Q (t+1)
      (by omega) (by omega) hn (hab (t+1) (by omega))
      (hL (t+1) (by omega)) (hR (t+1) (by omega))
  have hseam : (∑ t ∈ Finset.range (m+1), edgeSeam n (a (t+1)) (Q (t+1))) =
      ∑ t ∈ Finset.range (m+1),
        (edgeBelow n (Q (t+1)) + Q (t+1) n - edgePrefix n (a (t+1)) (Q (t+1))) := by
    apply Finset.sum_congr rfl
    intro t ht
    have htm := Finset.mem_range.mp ht
    exact edgeSeam_eq n (a (t+1)) (Q (t+1)) (ha (t+1) (by omega)).2
  rw [sum_panels_first_middle_last m, h0, hlast, hmid, hseam, edgePrefix_full n (Q 0) hn]
  have h := fan_boundary_telescoping m (fun t ↦ Q t n)
    (fun t ↦ edgeBelow n (Q t)) (fun t ↦ edgePrefix n (a t) (Q t))
    (H 0 (n-a 0) n) (H (m+1) (a (m+2)) n)
  linarith

end FanIdentity.Full
