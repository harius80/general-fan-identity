import FanIdentity.Full.MultiExitOrder
import FanIdentity.Full.TriangularPaths

/-! The positive endpoint sign for actual triangular-panel paths, with
the local order implication discharged by the proved grid-path lemma. -/
set_option autoImplicit false
namespace FanIdentity.Full.MultiExitOrder

open TriangularPaths

variable {N k : Nat}

theorem panel_paths_exits_ordered
    (exitStage : Fin N → Fin k) (inputPort : Nat → Fin N → Nat)
    (paths : (t : Nat) → (i : Fin N) → Path (inputPort t i))
    (β : Nat → Nat)
    (hinitial : StrictMono (inputPort 0))
    (hdisjoint : ∀ t i j, t ≤ (exitStage i).val → t ≤ (exitStage j).val →
      i ≠ j → (paths t i).Disjoint (paths t j))
    (hcontinue : ∀ t i, t < (exitStage i).val →
      inputPort (t+1) i = (paths t i).sink)
    (hexit : ∀ i, (paths (exitStage i).val i).sink < β (exitStage i).val)
    (hprefix : ∀ t i, t < (exitStage i).val → β t ≤ (paths t i).sink)
    {i j : Fin N} (hij : i < j) :
    Before (exitStage i).val (paths (exitStage i).val i).sink
      (exitStage j).val (paths (exitStage j).val j).sink := by
  apply exits_ordered exitStage inputPort (fun t i => (paths t i).sink) β
    hinitial _ hcontinue hexit hprefix hij
  intro t i j hti htj hinput
  apply Path.disjoint_sink_order (paths t i) (paths t j) hinput
  apply hdisjoint t i j hti htj
  intro heq
  subst j
  exact (lt_irrefl _ hinput)

theorem panel_paths_endpoint_identity
    (exitStage : Fin N → Fin k) (inputPort : Nat → Fin N → Nat)
    (paths : (t : Nat) → (i : Fin N) → Path (inputPort t i))
    (β : Nat → Nat)
    (hinitial : StrictMono (inputPort 0))
    (hdisjoint : ∀ t i j, t ≤ (exitStage i).val → t ≤ (exitStage j).val →
      i ≠ j → (paths t i).Disjoint (paths t j))
    (hcontinue : ∀ t i, t < (exitStage i).val →
      inputPort (t+1) i = (paths t i).sink)
    (hexit : ∀ i, (paths (exitStage i).val i).sink < β (exitStage i).val)
    (hprefix : ∀ t i, t < (exitStage i).val → β t ≤ (paths t i).sink)
    (canonicalStage canonicalPort : Fin N → Nat)
    (hcanonical : ∀ i j, i < j → Before (canonicalStage i) (canonicalPort i)
      (canonicalStage j) (canonicalPort j))
    (σ : Fin N → Fin N)
    (hstage : ∀ i, (exitStage i).val = canonicalStage (σ i))
    (hport : ∀ i, (paths (exitStage i).val i).sink = canonicalPort (σ i)) :
    ∀ i, σ i = i := by
  apply endpoint_identity exitStage inputPort (fun t i => (paths t i).sink) β
    hinitial _ hcontinue hexit hprefix canonicalStage canonicalPort hcanonical σ hstage hport
  intro t i j hti htj hinput
  apply Path.disjoint_sink_order (paths t i) (paths t j) hinput
  apply hdisjoint t i j hti htj
  intro heq
  subst j
  exact lt_irrefl _ hinput

end FanIdentity.Full.MultiExitOrder
