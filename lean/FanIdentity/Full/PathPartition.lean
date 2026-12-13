import FanIdentity.Full.GraphPartition
import FanIdentity.Full.GraphTransfer

set_option autoImplicit false
noncomputable section

namespace FanIdentity.Full.GraphRouting

open FlagDeterminants TriangularNetwork
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {k n : ℕ} {α : Fin (k+1) → ℕ}

/-- The literal acyclic fan sweep minor is the stacked path determinant.
The scalar transfer identity, physical boundary labels, transpose, and
endpoint permutation are all instantiated by the actual constructions. -/
theorem sweep_minor_eq_flagDet (hk : 2≤k) (ha : 1≤firstAlpha α)
    (hmass : ∑ t : Fin (k+1), α t=n) (x : ℕ → ℕ → ℕ → ℝˣ) :
    ((PathDeterminants.transfer (SweepNetwork.layers GraphNetwork.Edge
      (GraphNetwork.weight (fun t : Fin k => x t.val)))).submatrix
      Subtype.val (fun s => (canonicalEndpoint hk ha hmass s).val)).det =
      flagDet (fun (t : Fin k) b (c : Fin (n-firstAlpha α)) =>
        matrixRows (frame (fun u => panelMatrix n (x u)) (t.val+1)) b
          ⟨firstAlpha α+c.val,by have := c.isLt;omega⟩) (rightAlpha α) := by
  apply canonical_minor_eq_flagDet hk ha hmass
  intro i j
  exact GraphNetwork.transfer_eq_panel_frame_nat x (sinkLabel hmass j).1
    ⟨(sinkLabel hmass j).2,sinkLabel_lt_size hmass j⟩
    ⟨firstAlpha α+i.val,by have := i.isLt;omega⟩

end FanIdentity.Full.GraphRouting

namespace FanIdentity.Full

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem natTarget_mass (m n : ℕ) (a : ℕ → ℕ)
    (hsum : (∑ i ∈ Finset.range (m+3),a i)=n) :
    ∑ t : Fin (m+3),natTarget m a t=n := by
  change (∑ t : Fin (m+3),a t.val)=n
  rw [Fin.sum_univ_eq_sum_range a (m+3)]
  exact hsum

/-- The complete finite matching/path partition identity for arbitrary
real panel data. No recurrence, determinant certificate, path-family
certificate, matching-existence assumption, or genericity is required. -/
theorem split_partition_eq_targetPathDeterminant
    (m n : ℕ) (a : ℕ → ℕ)
    (hsum : (∑ i ∈ Finset.range (m+3),a i)=n) (ha : 1≤a 0)
    (H : ℕ → ℕ → ℕ → ℝ) (ε : ℝ) :
    partitionFunction (@edge (m+2) n)
      (splitBlack (natTarget m a)) (splitWhite (natTarget m a))
      (fun b w => Real.exp (rawEdgeScore (natPanels m H) b w / ε)) =
      Real.exp (referenceScore (n:=n) (natPanels m H) / ε) *
        targetPathDeterminant (m+2) n a (fun t i j => expUnit (H t i j / ε)) := by
  have hmass := natTarget_mass m n a hsum
  have hfirst : 1≤firstAlpha (natTarget m a) := ha
  rw [GraphHistory.split_partition_eq_canonical_sweep_minor
    (by omega : 2≤m+2) hfirst hmass]
  change Real.exp (referenceScore (n:=n) (natPanels m H) / ε) *
    ((PathDeterminants.transfer (SweepNetwork.layers GraphNetwork.Edge
      (GraphNetwork.weight (fun t : Fin (m+2) => fun i j => expUnit (H t.val i j / ε))))).submatrix
      Subtype.val (fun s => (GraphRouting.canonicalEndpoint
        (by omega : 2≤m+2) hfirst hmass s).val)).det = _
  rw [GraphRouting.sweep_minor_eq_flagDet (by omega : 2≤m+2) hfirst hmass
    (fun t i j => expUnit (H t i j / ε))]
  rfl

/-- The exact partition identity consumed by the tropical fan theorem,
now derived from the explicit split graph and explicit triangular network. -/
theorem fan_path_partition (m n : ℕ) (a : ℕ → ℕ)
    (h : IntegerPoint → ℝ)
    (hsum : (∑ i ∈ Finset.range (m+3),a i)=n) (ha : 1≤a 0) (ε : ℝ) :
    partitionFunction (@edge (m+2) n)
      (splitBlack (natTarget m a)) (splitWhite (natTarget m a))
      (fun b w => Real.exp (rawEdgeScore
        (natPanels m (fun t i j => h (fanPanelPoint n t i j))) b w / ε)) =
      Real.exp (referenceScore (n:=n)
        (natPanels m (fun t i j => h (fanPanelPoint n t i j))) / ε) *
        targetPathDeterminant (m+2) n a (exponentialPanels n h ε) :=
  split_partition_eq_targetPathDeterminant m n a hsum ha
    (fun t i j => h (fanPanelPoint n t i j)) ε

end FanIdentity.Full
