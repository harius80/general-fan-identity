import FanIdentity.Full.SweepBoundary
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace FanIdentity.Full.SweepNetwork

open Function
open SweepPaths PathDeterminants
open scoped BigOperators

variable {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]
variable (D A : Fin m → Prop) [DecidablePred D] [DecidablePred A]
variable (E : Fin m → Fin m → Prop) [DecidableRel E]
variable (W : Fin m → Fin m → Rˣ)

/-- Process a single vertex. Only the particle at that vertex can move;
all other particles retain their positions. -/
def chip (t : ℕ) : Matrix (Fin m) (Fin m) R := fun u v =>
  if u = v then 1 else if u.val = t ∧ E u v then ↑(W u v) else 0

def layers : List (Matrix (Fin m) (Fin m) R) :=
  (List.range m).map fun u => chip E W (m-1-u)

theorem layers_length : (layers E W).length = m := by simp [layers]

theorem layers_get (u : ℕ) (hu : u < m) :
    ((layers E W)[u]?).getD 0 = chip E W (m-1-u) := by simp [layers,hu]

theorem chip_nonzero_iff (t : ℕ) (u v : Fin m) :
    chip E W t u v ≠ 0 ↔ u = v ∨ (u.val = t ∧ E u v) := by
  classical
  by_cases h : u = v
  · simp [chip,h]
  · by_cases he : u.val = t ∧ E u v
    · simp [chip,h,he,Units.ne_zero]
    · simp [chip,h,he]

def Legal (H : History D A) : Prop :=
  ∀ t s, H.state (t+1) s ≠ H.state t s → E (H.state t s) (H.state (t+1) s)

def historyTrace (H : History D A) : List (Sources D A → Fin m) :=
  traceOfStates m (fun u => H.state (m-u))

theorem historyTrace_mem (H : History D A) :
    historyTrace D A H ∈ histories (layers E W) Subtype.val
      (fun s => (H.finish s).val) := by
  have hm := traceOfStates_mem (layers E W) (fun u => H.state (m-u))
    (fun u _ => H.distinct (m-u))
  simpa [layers_length,historyTrace,funext H.start,funext H.finish_state] using hm

theorem history_step_chip_nonzero (H : History D A) (hH : Legal D A E H) (t : ℕ)
    (s : Sources D A) : chip E W t (H.state t s) (H.state (t+1) s) ≠ 0 := by
  rw [chip_nonzero_iff]
  rcases H.step t s with hs | hm
  · exact Or.inl hs.symm
  · exact Or.inr ⟨hm.1,hH t s (ne_of_gt hm.2.2.2)⟩

theorem historyTrace_weight (H : History D A) :
    historyWeight (layers E W) (historyTrace D A H) =
      ∏ t ∈ Finset.range m, ∏ s : Sources D A,
        chip E W t (H.state t s) (H.state (t+1) s) := by
  change historyWeight (layers E W) (traceOfStates m (fun u => H.state (m-u))) = _
  have hw := historyWeight_traceOfStates (layers E W) (fun u => H.state (m-u))
  simp only [layers_length] at hw
  rw [hw]
  have hg : ∀ u ∈ Finset.range m,
      stepWeight (((layers E W)[u]?).getD 0)
        (H.state (m-(u+1))) (H.state (m-u)) =
      ∏ s : Sources D A, chip E W (m-1-u)
        (H.state (m-1-u) s) (H.state (m-1-u+1) s) := by
    intro u hu
    have hu' := Finset.mem_range.mp hu
    rw [layers_get E W u hu']
    have h₁ : m-(u+1) = m-1-u := by omega
    have h₂ : m-u = m-1-u+1 := by omega
    simp only [stepWeight,h₁,h₂]
  rw [Finset.prod_congr rfl hg]
  exact Finset.prod_range_reflect (fun t => ∏ s : Sources D A,
    chip E W t (H.state t s) (H.state (t+1) s)) m

theorem historyTrace_nonzero (H : History D A) (hH : Legal D A E H) :
    historyWeight (layers E W) (historyTrace D A H) ≠ 0 := by
  rw [historyTrace_weight]
  apply Finset.prod_ne_zero_iff.mpr
  intro t _
  apply Finset.prod_ne_zero_iff.mpr
  intro s _
  exact history_step_chip_nonzero D A E W H hH t s

section Converse

variable (hE : ∀ u v, E u v → (D u ∨ A u) ∧ u < v)
variable (e : Sources D A ≃ Sinks D A)
variable (tr : List (Sources D A → Fin m))
variable (htr : tr ∈ histories (layers E W) Subtype.val (fun s => (e s).val))
variable (hw : historyWeight (layers E W) tr ≠ 0)

def readState (t : ℕ) : Sources D A → Fin m :=
  stateAt tr Subtype.val (m-t)

include htr hw in
theorem readState_chip (t : ℕ) (ht : t < m) (s : Sources D A) :
    chip E W t (readState D A tr t s) (readState D A tr (t+1) s) ≠ 0 := by
  have hu : m-1-t < m := by omega
  have hn := historyWeight_nonzero_step (layers E W) Subtype.val (fun s => (e s).val)
    Subtype.val tr htr hw (m-1-t) (by simpa [layers_length] using hu) s
  rw [layers_get E W _ hu] at hn
  have h₀ : m-1-(m-1-t) = t := by omega
  have h₁ : m-1-t+1 = m-t := by omega
  have h₂ : m-1-t = m-(t+1) := by omega
  rw [h₀,h₁,h₂] at hn
  exact hn

def fullConcreteHistory : SweepBoundary.FullHistory D A where
  state := readState D A tr
  start := by
    intro s
    have h := congrFun (stateAt_last (layers E W) Subtype.val (fun s => (e s).val)
      Subtype.val tr htr) s
    simpa [readState,layers_length] using h
  distinct := by
    intro t
    apply stateAt_injective (layers E W) Subtype.val (fun s => (e s).val) Subtype.val
      Subtype.val_injective (Subtype.val_injective.comp e.injective) tr htr (m-t)
    rw [layers_length]
    omega
  step := by
    intro t s
    by_cases ht : t < m
    · have hc := (chip_nonzero_iff E W t _ _).mp (readState_chip D A E W e tr htr hw t ht s)
      rcases hc with heq | ⟨htime,hedge⟩
      · exact Or.inl heq.symm
      · exact Or.inr ⟨htime,(hE _ _ hedge).2⟩
    · left
      simp [readState,Nat.sub_eq_zero_of_le (show m ≤ t by omega),
        Nat.sub_eq_zero_of_le (show m ≤ t+1 by omega)]
  finish := e
  finish_state := by
    intro s
    have h := congrFun (stateAt_head (layers E W) Subtype.val (fun s => (e s).val)
      Subtype.val tr htr) s
    simpa [readState] using h

def concreteHistory : History D A :=
  (fullConcreteHistory D A E W hE e tr htr hw).toHistory_of_source_support (by
    intro t s hm
    have ht : t < m := by
      rcases (fullConcreteHistory D A E W hE e tr htr hw).step t s with hs | hmove
      · exact False.elim ((ne_of_lt hm) hs.symm)
      · have hbound := ((fullConcreteHistory D A E W hE e tr htr hw).state t s).isLt
        omega
    have hc := (chip_nonzero_iff E W t _ _).mp
      (readState_chip D A E W e tr htr hw t ht s)
    rcases hc with hs | ⟨_,he⟩
    · exact False.elim ((ne_of_lt hm) hs)
    · exact (hE _ _ he).1)

theorem concreteHistory_legal : Legal D A E (concreteHistory D A E W hE e tr htr hw) := by
  intro t s hne
  by_cases ht : t < m
  · have hc := (chip_nonzero_iff E W t _ _).mp (readState_chip D A E W e tr htr hw t ht s)
    rcases hc with heq | ⟨_,he⟩
    · exact False.elim (hne heq.symm)
    · exact he
  · have hsame : readState D A tr (t+1) s = readState D A tr t s := by
      simp [readState,Nat.sub_eq_zero_of_le (show m ≤ t by omega),
        Nat.sub_eq_zero_of_le (show m ≤ t+1 by omega)]
    exact False.elim (hne hsame)

theorem historyTrace_concreteHistory :
    historyTrace D A (concreteHistory D A E W hE e tr htr hw) = tr := by
  have hlen := histories_length (layers E W) Subtype.val (fun s => (e s).val) tr htr
  simp only [layers_length] at hlen
  apply list_eq_of_stateAt_eq _ _ Subtype.val
  · simpa [historyTrace,traceOfStates_length] using hlen.symm
  · intro u hu
    have hum : u ≤ m := by
      have hu' : u < m+1 := by simpa [historyTrace,traceOfStates_length] using hu
      omega
    rw [historyTrace,stateAt_traceOfStates m _ Subtype.val u hum]
    simp only [concreteHistory,SweepBoundary.FullHistory.toHistory_of_source_support,
      SweepBoundary.FullHistory.toHistory,fullConcreteHistory,readState,
      show m-(m-u) = u by omega]

end Converse

theorem concreteHistory_historyTrace
    (hE : ∀ u v, E u v → (D u ∨ A u) ∧ u < v)
    (H : History D A) (hH : Legal D A E H) :
    concreteHistory D A E W hE H.finish (historyTrace D A H)
      (historyTrace_mem D A E W H) (historyTrace_nonzero D A E W H hH) = H := by
  apply History.ext_state
  funext t s
  change stateAt (historyTrace D A H) Subtype.val (m-t) s = H.state t s
  rw [historyTrace,stateAt_traceOfStates m _ Subtype.val (m-t) (by omega)]
  by_cases ht : t ≤ m
  · rw [show m-(m-t) = t by omega]
  · have hstay := H.stays_after s m t (by omega) (H.state m s).isLt
    simpa [Nat.sub_eq_zero_of_le (show m ≤ t by omega)] using hstay.symm

end FanIdentity.Full.SweepNetwork
