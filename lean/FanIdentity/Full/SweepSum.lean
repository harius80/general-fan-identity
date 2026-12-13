import FanIdentity.Full.SweepNetwork

set_option autoImplicit false
noncomputable section

namespace FanIdentity.Full.SweepNetwork

open Function SweepPaths PathDeterminants
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]
variable (D A : Fin m → Prop) [DecidablePred D] [DecidablePred A]
variable (E : Fin m → Fin m → Prop) [DecidableRel E]
variable (W : Fin m → Fin m → Rˣ)
variable (hE : ∀ u v, E u v → (D u ∨ A u) ∧ u < v)
variable (e : Sources D A ≃ Sinks D A)

def LegalHistoryAt := {H : History D A // Legal D A E H ∧ H.finish = e}

def NonzeroTrace := {tr : List (Sources D A → Fin m) //
  tr ∈ histories (layers E W) Subtype.val (fun s => (e s).val) ∧
    historyWeight (layers E W) tr ≠ 0}

instance legalHistoryAtFintype : Fintype (LegalHistoryAt D A E e) := by
  unfold LegalHistoryAt
  infer_instance

instance nonzeroTraceFintype : Fintype (NonzeroTrace D A E W e) := by
  classical
  apply Fintype.ofFinset
    ((histories (layers E W) Subtype.val (fun s => (e s).val)).toFinset.filter
      (fun tr => historyWeight (layers E W) tr ≠ 0))
  intro tr
  simp only [Finset.mem_filter,List.mem_toFinset,Set.mem_setOf_eq]
  rfl

/-- Exact equivalence between independent source-labelled histories and
the actual nonzero traces in the determinant expansion. -/
def historyTraceEquiv : LegalHistoryAt D A E e ≃ NonzeroTrace D A E W e where
  toFun H := ⟨historyTrace D A H.val,by
    constructor
    · have hm := historyTrace_mem D A E W H.val
      simpa only [H.property.2] using hm
    · exact historyTrace_nonzero D A E W H.val H.property.1⟩
  invFun tr := ⟨concreteHistory D A E W hE e tr.val tr.property.1 tr.property.2,
    concreteHistory_legal D A E W hE e tr.val tr.property.1 tr.property.2,rfl⟩
  left_inv := by
    intro H
    apply Subtype.ext
    change concreteHistory D A E W hE e (historyTrace D A H.val) _ _ = H.val
    apply History.ext_state
    have hp := congrArg History.state
      (concreteHistory_historyTrace D A E W hE H.val H.property.1)
    exact hp
  right_inv := by
    intro tr
    apply Subtype.ext
    exact historyTrace_concreteHistory D A E W hE e tr.val tr.property.1 tr.property.2

include hE in
/-- No trace is counted twice, and traces with zero weight contribute
nothing. The remaining terms are exactly the legal matching histories. -/
theorem histories_sum_eq_legal_histories :
    ((histories (layers E W) Subtype.val (fun s => (e s).val)).map
      (historyWeight (layers E W))).sum =
    ∑ H : LegalHistoryAt D A E e,
      historyWeight (layers E W) (historyTrace D A H.val) := by
  classical
  rw [←List.sum_toFinset _ (histories_nodup _ _ _)]
  rw [←Finset.sum_filter_ne_zero]
  have hs :
      (∑ tr ∈ (histories (layers E W) Subtype.val (fun s => (e s).val)).toFinset.filter
        (fun tr => historyWeight (layers E W) tr ≠ 0), historyWeight (layers E W) tr) =
      ∑ tr : NonzeroTrace D A E W e, historyWeight (layers E W) tr.val := by
    apply Finset.sum_subtype
    intro tr
    simp only [Finset.mem_filter,List.mem_toFinset]
  rw [hs]
  exact (Fintype.sum_equiv (historyTraceEquiv D A E W hE e)
    (fun H => historyWeight (layers E W) (historyTrace D A H.val))
    (fun tr => historyWeight (layers E W) tr.val) (fun _ => rfl)).symm

include hE in
/-- If geometry forces the canonical endpoint pairing for every legal
history, all nonzero terms with a different determinant permutation vanish.
The proof relabels actual traces; no sign assumption is introduced. -/
theorem nonzero_permutation_eq_one
    (hend : ∀ H : History D A, Legal D A E H → H.finish = e)
    (σ : Equiv.Perm (Sources D A))
    (tr : List (Sources D A → Fin m))
    (htr : tr ∈ histories (layers E W) (Subtype.val ∘ σ) (fun s => (e s).val))
    (hw : historyWeight (layers E W) tr ≠ 0) : σ = 1 := by
  let z : ℕ → Sources D A → Fin m := fun u s => stateAt tr Subtype.val u (σ.symm s)
  let e' : Sources D A ≃ Sinks D A := σ.symm.trans e
  have hz : ∀ u, u ≤ m → Injective (z u) := by
    intro u hu
    exact (stateAt_injective (layers E W) (Subtype.val ∘ σ) (fun s => (e s).val)
      Subtype.val (Subtype.val_injective.comp σ.injective)
      (Subtype.val_injective.comp e.injective) tr htr u
      (by simpa only [layers_length] using hu)).comp σ.symm.injective
  have hzlast : z m = Subtype.val := by
    funext s
    have hl := congrFun (stateAt_last (layers E W) (Subtype.val ∘ σ)
      (fun s => (e s).val) Subtype.val tr htr) (σ.symm s)
    simpa [z,layers_length] using hl
  have hzfirst : z 0 = fun s => (e' s).val := by
    funext s
    have hh := congrFun (stateAt_head (layers E W) (Subtype.val ∘ σ)
      (fun s => (e s).val) Subtype.val tr htr) (σ.symm s)
    exact hh
  have ht' : traceOfStates m z ∈ histories (layers E W) Subtype.val (fun s => (e' s).val) := by
    have hh := traceOfStates_mem (layers E W) z (by
      intro u hu
      exact hz u (by simpa only [layers_length] using hu))
    simpa only [layers_length,hzlast,hzfirst] using hh
  have hw' : historyWeight (layers E W) (traceOfStates m z) ≠ 0 := by
    have hp := historyWeight_traceOfStates (layers E W) z
    simp only [layers_length] at hp
    rw [hp]
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    exact historyWeight_nonzero_step (layers E W) (Subtype.val ∘ σ)
      (fun s => (e s).val) Subtype.val tr htr hw u
      (by simpa only [layers_length] using Finset.mem_range.mp hu) (σ.symm s)
  have he : e' = e := hend (concreteHistory D A E W hE e' (traceOfStates m z) ht' hw')
    (concreteHistory_legal D A E W hE e' (traceOfStates m z) ht' hw')
  apply Equiv.ext
  intro s
  have h := congrArg (fun f : Sources D A ≃ Sinks D A => f (σ s)) he
  have h' : s = σ s := e.injective (by simpa [e'] using h)
  exact h'.symm

include hE in
/-- The full unmasked acyclic sweep determinant is the positive weighted
sum over legal histories whenever the proved planar geometry fixes their
endpoint pairing. -/
theorem det_transfer_eq_legal_histories
    (hend : ∀ H : History D A, Legal D A E H → H.finish = e) :
    ((transfer (layers E W)).submatrix Subtype.val (fun s => (e s).val)).det =
      ∑ H : LegalHistoryAt D A E e,
        historyWeight (layers E W) (historyTrace D A H.val) := by
  classical
  rw [det_transfer_eq_signed_histories]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Sources D A))]
  · simpa using histories_sum_eq_legal_histories D A E W hE e
  · intro σ _ hσ
    have hz : ((histories (layers E W) (Subtype.val ∘ σ) (fun s => (e s).val)).map
        (historyWeight (layers E W))).sum = 0 := by
      apply List.sum_eq_zero
      intro w hw
      rcases List.mem_map.mp hw with ⟨tr,htr,rfl⟩
      by_contra hne
      exact hσ (nonzero_permutation_eq_one D A E W hE e hend σ tr htr hne)
    rw [hz,mul_zero]
  · simp

end FanIdentity.Full.SweepNetwork
