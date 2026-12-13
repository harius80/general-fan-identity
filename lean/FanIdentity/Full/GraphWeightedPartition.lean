import FanIdentity.Full.GraphExponential
import FanIdentity.Full.GraphHistory
import FanIdentity.Full.PartitionLimit

set_option autoImplicit false
noncomputable section

namespace FanIdentity.Full.GraphHistory

open SweepPaths SweepNetwork PathDeterminants GraphRouting GraphNetwork
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {k n : ℕ} {α : Fin (k+1) → ℕ}

theorem orderedScore_contracted (H : PanelHeights k) (M : SplitMatchings (n:=n) α) :
    (∑ v : {v // Domain (n:=n) α v}, orderedArcScore H v.val (orderedSuccessor M v).val) =
      contractedScore H (matchingContractedEquiv α M) := by
  unfold contractedScore
  apply Fintype.sum_equiv (orderedMaskEquiv (referenceActive α)).symm
  intro v
  unfold orderedArcScore
  rw [orderedSuccessor_physical]
  rfl

/-- The exact weight of the history corresponding to an actual matching,
with the reference matching contribution removed. -/
theorem matching_history_weight (H : PanelHeights k) (ε : ℝ)
    (M : SplitMatchings (n:=n) α) :
    historyWeight (layers Edge (weight (exponentialData H ε)))
      (historyTrace (Domain α) (Codomain α) (GraphRouting.history M)) =
      Real.exp (contractedScore H (matchingContractedEquiv α M) / ε) := by
  rw [layers_exponential]
  have hw := historyTrace_exp_weight (Domain α) (Codomain α) Edge
    (orderedArcScore H) ε (orderedArcScore_self H) (GraphRouting.history M)
    (matchingHistoryEquiv α M).property
  rw [hw]
  unfold GraphRouting.history
  rw [reconstruct_historyOfFlow,orderedScore_contracted]

def historyAtEquiv (e : Source (n:=n) α ≃ Sinks (Domain α) (Codomain α))
    (hend : ∀ H : History (Domain (n:=n) α) (Codomain α),
      Legal (Domain α) (Codomain α) Edge H → H.finish=e) :
    LegalHistories (n:=n) α ≃ LegalHistoryAt (Domain α) (Codomain α) Edge e where
  toFun H := ⟨H.val,H.property,hend H.val H.property⟩
  invFun H := ⟨H.val,H.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Full finite partition identity for the literal graph and literal
unmasked sweep matrix. Endpoint order is the sole geometric input here;
all matching/path bijections and all weight factors are already proved. -/
theorem split_partition_eq_sweep_minor (ha : 1≤firstAlpha α)
    (e : Source (n:=n) α ≃ Sinks (Domain α) (Codomain α))
    (hend : ∀ H : History (Domain (n:=n) α) (Codomain α),
      Legal (Domain α) (Codomain α) Edge H → H.finish=e)
    (H : PanelHeights k) (ε : ℝ) :
    partitionFunction (@edge k n) (splitBlack α) (splitWhite α)
      (fun b w => Real.exp (rawEdgeScore H b w / ε)) =
      Real.exp (referenceScore (n:=n) H / ε) *
        ((transfer (layers Edge (weight (exponentialData H ε)))).submatrix
          Subtype.val (fun s => (e s).val)).det := by
  rw [partitionFunction_exp]
  rw [det_transfer_eq_legal_histories (Domain α) (Codomain α) Edge
    (weight (exponentialData H ε)) (edge_source_support ha) e hend]
  let eqv := (matchingHistoryEquiv (n:=n) α).trans (historyAtEquiv e hend)
  have hsum :
      (∑ M : SplitMatchings (n:=n) α,
        Real.exp (contractedScore H (matchingContractedEquiv α M) / ε)) =
      ∑ P : LegalHistoryAt (Domain α) (Codomain α) Edge e,
        historyWeight (layers Edge (weight (exponentialData H ε)))
          (historyTrace (Domain α) (Codomain α) P.val) := by
    apply Fintype.sum_equiv eqv
    intro M
    exact (matching_history_weight H ε M).symm
  rw [←hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  rw [matchingScore_contraction,add_div,Real.exp_add]

end FanIdentity.Full.GraphHistory
