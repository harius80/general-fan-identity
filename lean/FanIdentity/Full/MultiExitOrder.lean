import Mathlib.Order.WellFounded
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

/-! Prefix exits preserve the initial source order across any number of
triangular panels. This is the positive-sign step in the multi-exit minor. -/
set_option autoImplicit false
namespace FanIdentity.Full.MultiExitOrder

variable {N k : Nat}

/-- Lexicographic order on the stage and within-stage port of an exit. -/
def Before (s p t q : Nat) : Prop := s < t ∨ (s=t ∧ p<q)

theorem before_asymm {s p t q : Nat} (h : Before s p t q) : ¬ Before t q s p := by
  unfold Before at *
  omega

/-- The source order remains strict as long as both paths are active. -/
theorem input_order_until (exitStage : Fin N → Fin k)
    (inputPort outputPort : Nat → Fin N → Nat)
    (hinitial : StrictMono (inputPort 0))
    (hlocal : ∀ t i j, t ≤ (exitStage i).val → t ≤ (exitStage j).val →
      inputPort t i < inputPort t j → outputPort t i < outputPort t j)
    (hcontinue : ∀ t i, t < (exitStage i).val → inputPort (t+1) i = outputPort t i)
    {i j : Fin N} (hij : i < j) (t : Nat)
    (hti : t ≤ (exitStage i).val) (htj : t ≤ (exitStage j).val) :
    inputPort t i < inputPort t j := by
  induction t with
  | zero => exact hinitial hij
  | succ t ih =>
    rw [hcontinue t i (by omega), hcontinue t j (by omega)]
    apply hlocal t i j (by omega) (by omega)
    exact ih (by omega) (by omega)

/-- Since all exits at a stage form the lowest-port prefix, an earlier
source must exit no later than a later source; ties preserve port order. -/
theorem exits_ordered (exitStage : Fin N → Fin k)
    (inputPort outputPort : Nat → Fin N → Nat) (β : Nat → Nat)
    (hinitial : StrictMono (inputPort 0))
    (hlocal : ∀ t i j, t ≤ (exitStage i).val → t ≤ (exitStage j).val →
      inputPort t i < inputPort t j → outputPort t i < outputPort t j)
    (hcontinue : ∀ t i, t < (exitStage i).val → inputPort (t+1) i = outputPort t i)
    (hexit : ∀ i, outputPort (exitStage i).val i < β (exitStage i).val)
    (hprefix : ∀ t i, t < (exitStage i).val → β t ≤ outputPort t i)
    {i j : Fin N} (hij : i < j) :
    Before (exitStage i).val (outputPort (exitStage i).val i)
      (exitStage j).val (outputPort (exitStage j).val j) := by
  have hstage : (exitStage i).val ≤ (exitStage j).val := by
    by_contra h
    have hji : (exitStage j).val < (exitStage i).val := by omega
    have ho := hlocal (exitStage j).val i j (by omega) (by omega)
      (input_order_until exitStage inputPort outputPort hinitial hlocal hcontinue hij
        (exitStage j).val (by omega) (by omega))
    have hp := hprefix (exitStage j).val i hji
    have he := hexit j
    omega
  by_cases hlt : (exitStage i).val < (exitStage j).val
  · exact Or.inl hlt
  · have heq : (exitStage i).val = (exitStage j).val := by omega
    refine Or.inr ⟨heq, ?_⟩
    have ho := hlocal (exitStage i).val i j (by omega) (by omega)
      (input_order_until exitStage inputPort outputPort hinitial hlocal hcontinue hij
        (exitStage i).val (by omega) (by omega))
    simpa only [heq] using ho

/-- A strictly increasing self-map of the finite source interval is identity. -/
theorem strictMono_fin_identity (f : Fin N → Fin N) (hf : StrictMono f) :
    ∀ i, f i = i := by
  intro i
  exact le_antisymm (hf.le_id i) (hf.id_le i)

/-- Matching a lexicographically ordered list of exits to the ordered
sources forces the identity endpoint permutation. -/
theorem endpoint_identity (exitStage : Fin N → Fin k)
    (inputPort outputPort : Nat → Fin N → Nat) (β : Nat → Nat)
    (hinitial : StrictMono (inputPort 0))
    (hlocal : ∀ t i j, t ≤ (exitStage i).val → t ≤ (exitStage j).val →
      inputPort t i < inputPort t j → outputPort t i < outputPort t j)
    (hcontinue : ∀ t i, t < (exitStage i).val → inputPort (t+1) i = outputPort t i)
    (hexit : ∀ i, outputPort (exitStage i).val i < β (exitStage i).val)
    (hprefix : ∀ t i, t < (exitStage i).val → β t ≤ outputPort t i)
    (canonicalStage canonicalPort : Fin N → Nat)
    (hcanonical : ∀ i j, i < j → Before (canonicalStage i) (canonicalPort i)
      (canonicalStage j) (canonicalPort j))
    (σ : Fin N → Fin N)
    (hstage : ∀ i, (exitStage i).val = canonicalStage (σ i))
    (hport : ∀ i, outputPort (exitStage i).val i = canonicalPort (σ i)) :
    ∀ i, σ i = i := by
  apply strictMono_fin_identity σ
  intro i j hij
  have h := exits_ordered exitStage inputPort outputPort β hinitial hlocal hcontinue
    hexit hprefix hij
  rw [hport i, hport j, hstage i, hstage j] at h
  by_contra hnot
  have hle : σ j ≤ σ i := le_of_not_gt hnot
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact before_asymm h (hcanonical _ _ hlt)
  · rw [heq] at h
    unfold Before at h
    omega

end FanIdentity.Full.MultiExitOrder
