import FanIdentity.Full.GraphWeightedPartition
import FanIdentity.Full.SinkEnumeration
import FanIdentity.Full.FlagCompletion

set_option autoImplicit false
noncomputable section

namespace FanIdentity.Full.GraphHistory

open SweepPaths SweepNetwork PathDeterminants GraphRouting GraphNetwork
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {k n : ℕ} {α : Fin (k+1) → ℕ}

theorem canonical_finish (hk : 2≤k) (ha : 1≤firstAlpha α)
    (hmass : ∑ t : Fin (k+1), α t=n)
    (H : History (Domain (n:=n) α) (Codomain α))
    (hH : Legal (Domain α) (Codomain α) Edge H) :
    H.finish=canonicalEndpoint hk ha hmass := by
  apply legal_finish_eq_of_ordered hk ha (canonicalEndpoint hk ha hmass) _ H hH
  intro i j hij
  unfold GraphHistory.sinkVertex
  simp only [canonicalEndpoint_sourceEquiv]
  exact sinkEquiv_ordered hk ha hmass hij

/-- Literal graph partition equals its canonically ordered full-sweep minor.
All endpoint-order and matching-to-path assumptions are now discharged. -/
theorem split_partition_eq_canonical_sweep_minor (hk : 2≤k) (ha : 1≤firstAlpha α)
    (hmass : ∑ t : Fin (k+1), α t=n) (H : PanelHeights k) (ε : ℝ) :
    partitionFunction (@edge k n) (splitBlack α) (splitWhite α)
      (fun b w => Real.exp (rawEdgeScore H b w / ε)) =
      Real.exp (referenceScore (n:=n) H / ε) *
        ((transfer (layers Edge (weight (exponentialData H ε)))).submatrix
          Subtype.val (fun s => (canonicalEndpoint hk ha hmass s).val)).det :=
  split_partition_eq_sweep_minor ha (canonicalEndpoint hk ha hmass)
    (canonical_finish hk ha hmass) H ε

end FanIdentity.Full.GraphHistory

namespace FanIdentity.Full.GraphRouting

open Matrix FlagDeterminants
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {k n : ℕ} {α : Fin (k+1) → ℕ}
variable {R : Type*} [Field R]

/-- Reindex both ends by increasing physical boundary labels. The determinant
is unchanged: the topological order is not used as a boundary sign order. -/
theorem canonical_minor_reindex (hk : 2≤k) (ha : 1≤firstAlpha α)
    (hmass : ∑ t : Fin (k+1), α t=n)
    (P : Matrix (Fin (k*(n*n))) (Fin (k*(n*n))) R) :
    (P.submatrix Subtype.val (fun s => (canonicalEndpoint hk ha hmass s).val)).det =
      (P.submatrix (fun i => (sourceOfIndex hk ha i).val)
        (fun i => (sinkOfIndex hk ha hmass i).val)).det := by
  rw [←Matrix.det_submatrix_equiv_self (sourceEquiv hk ha)
    (P.submatrix Subtype.val (fun s => (canonicalEndpoint hk ha hmass s).val))]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,canonicalEndpoint_sourceEquiv]
  rfl

/-- The canonically labelled physical minor is the literal stacked frame
determinant once its individual source-to-sink entries are identified. -/
theorem canonical_minor_eq_flagDet (hk : 2≤k) (ha : 1≤firstAlpha α)
    (hmass : ∑ t : Fin (k+1), α t=n)
    (P : Matrix (Fin (k*(n*n))) (Fin (k*(n*n))) R)
    (T : ℕ → Matrix (Fin n) (Fin n) R)
    (hentry : ∀ i j : Fin (n-firstAlpha α),
      P (sourceOfIndex hk ha i).val (sinkOfIndex hk ha hmass j).val =
        frame T ((sinkLabel hmass j).1.val+1)
          ⟨(sinkLabel hmass j).2,sinkLabel_lt_size hmass j⟩
          ⟨firstAlpha α+i.val,by have := i.isLt;omega⟩) :
    (P.submatrix Subtype.val (fun s => (canonicalEndpoint hk ha hmass s).val)).det =
      flagDet (fun (t : Fin k) b (c : Fin (n-firstAlpha α)) =>
        matrixRows (frame T (t.val+1)) b
          ⟨firstAlpha α+c.val,by have := c.isLt;omega⟩) (rightAlpha α) := by
  rw [canonical_minor_reindex hk ha hmass P,←Matrix.det_transpose]
  unfold flagDet
  congr 1
  ext i j
  rw [stackMatrix_labels _ _ (exit_mass hmass) i]
  change P (sourceOfIndex hk ha j).val (sinkOfIndex hk ha hmass i).val = _
  rw [hentry]
  unfold matrixRows
  have hb := sinkLabel_lt_size hmass i
  unfold sinkLabel at hb ⊢
  rw [dif_pos hb]

end FanIdentity.Full.GraphRouting
