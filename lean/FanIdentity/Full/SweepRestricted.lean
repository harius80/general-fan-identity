import FanIdentity.Full.SweepNetwork

/-! Edge restrictions are transported through the proved flow/history
bijection in both directions. This allows the sweep to use the literal
fan graph instead of an unconstrained complete directed graph. -/
noncomputable section
namespace FanIdentity.Full.SweepPaths
attribute [local instance] Classical.propDecidable
variable {m : Nat} {D A : Fin m → Prop} [DecidablePred D] [DecidablePred A]

/-- Every nonfixed matching arrow belongs to the actual directed graph. -/
def FlowUses (E : Fin m → Fin m → Prop) (f : {v // D v} ≃ {v // A v}) : Prop :=
  ∀v, (f v).val ≠ v.val → E v.val (f v).val

/-- Every nonstationary particle move belongs to the actual directed graph. -/
abbrev HistoryUses (E : Fin m → Fin m → Prop) (H : History D A) : Prop :=
  SweepNetwork.Legal D A E H

theorem historyOfFlow_uses (E : Fin m → Fin m → Prop)
    (f : {v // D v} ≃ {v // A v})
    (hf : ∀v, (f v).val ≠ v.val → v.val < (f v).val)
    (he : FlowUses E f) : HistoryUses E (historyOfFlow f hf) := by
  intro t s hne
  change sweep D A f (t+1) s ≠ sweep D A f t s at hne
  change E (sweep D A f t s) (sweep D A f (t+1) s)
  simp only [sweep] at hne ⊢
  split_ifs at hne ⊢ with ht
  · unfold advance at hne ⊢
    split_ifs at hne ⊢ with hd
    · exact he ⟨sweep D A f t s,hd⟩ hne
    · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)

theorem reconstruct_uses (E : Fin m → Fin m → Prop) (H : History D A)
    (he : HistoryUses E H) : FlowUses E H.reconstruct := by
  intro v hne
  change H.nextValue v ≠ v.val at hne
  have ho : H.Occupied v.val := by
    by_contra ho
    exact hne (H.nextValue_of_unoccupied v ho)
  let s := Classical.choose ho
  have hs : H.state v.val.val s=v.val := Classical.choose_spec ho
  change E v.val (H.nextValue v)
  rw [H.nextValue_of_occupied v s hs]
  have hn : H.state (v.val.val+1) s ≠ H.state v.val.val s := by
    rw [hs]
    exact H.occupied_domain_moves v.property s hs
  simpa only [hs] using he v.val.val s hn

/-- The complete local arc condition is preserved by the flow/history
bijection, including recovery of unused fixed vertices. -/
theorem historyOfFlow_uses_iff (E : Fin m → Fin m → Prop)
    (f : {v // D v} ≃ {v // A v})
    (hf : ∀v, (f v).val ≠ v.val → v.val < (f v).val) :
    HistoryUses E (historyOfFlow f hf) ↔ FlowUses E f := by
  constructor
  · intro he
    have h := reconstruct_uses E (historyOfFlow f hf) he
    simpa only [reconstruct_historyOfFlow] using h
  · exact historyOfFlow_uses E f hf

/-- Literal-graph partial matchings are in bijection with collision-free
sweep histories using only literal-graph arcs. -/
def restrictedFlowHistoryEquiv (E : Fin m → Fin m → Prop) :
    {f : OrderedFlows D A // FlowUses E f.val} ≃
      {H : History D A // HistoryUses E H} :=
  (orderedFlowHistoryEquiv D A).subtypeEquiv
    (fun f => (historyOfFlow_uses_iff E f.val f.property).symm)

end FanIdentity.Full.SweepPaths
