import FanIdentity.Full.GraphNetwork
import FanIdentity.Full.SweepExponential

set_option autoImplicit false
noncomputable section

namespace FanIdentity.Full.GraphNetwork
attribute [local instance] Classical.propDecidable

variable {k n : ℕ}

def exponentialData (H : PanelHeights k) (ε : ℝ) : Fin k → ℕ → ℕ → ℝˣ :=
  fun t i j => expUnit (H t i j / ε)

def orderedArcScore (H : PanelHeights k) (u v : Fin (k*(n*n))) : ℝ :=
  networkArcScore H (topologicalEquiv.symm u) (topologicalEquiv.symm v)

@[simp] theorem orderedArcScore_self (H : PanelHeights k) (u : Fin (k*(n*n))) :
    orderedArcScore H u u = 0 := by simp [orderedArcScore,networkArcScore]

theorem physicalWeight_exponential (H : PanelHeights k) (ε : ℝ)
    (b c : Black k n) (hne : c ≠ b) :
    (physicalWeight (exponentialData H ε) b c : ℝ) =
      Real.exp (networkArcScore H b c / ε) := by
  unfold physicalWeight networkArcScore
  rw [if_neg hne]
  split_ifs <;> simp only [exponentialData,Units.val_div_eq_div_val,expUnit_coe,
    Units.val_one,zero_div,Real.exp_zero,sub_div,Real.exp_sub]

/-- Literal ratio weights and exponentiated arc scores give the same
vertex-sweep chip, including its weight-one stationary entries. -/
theorem chip_exponential (H : PanelHeights k) (ε : ℝ) (t : ℕ) :
    SweepNetwork.chip Edge (weight (exponentialData H ε)) t =
      SweepNetwork.chip Edge (SweepNetwork.exponentialWeights (orderedArcScore (n:=n) H) ε) t := by
  classical
  ext u v
  by_cases h : u=v
  · simp [SweepNetwork.chip,h]
  · by_cases he : u.val=t ∧ Edge u v
    · simp only [SweepNetwork.chip,if_neg h,if_pos he,
        SweepNetwork.exponentialWeights,expUnit_coe]
      exact physicalWeight_exponential H ε _ _ (by
        intro heq
        exact h (topologicalEquiv.symm.injective heq).symm)
    · simp only [SweepNetwork.chip,if_neg h,if_neg he]

theorem layers_exponential (H : PanelHeights k) (ε : ℝ) :
    SweepNetwork.layers Edge (weight (exponentialData H ε)) =
      SweepNetwork.layers Edge
        (SweepNetwork.exponentialWeights (orderedArcScore (n:=n) H) ε) := by
  unfold SweepNetwork.layers
  congr 1
  funext t
  exact chip_exponential H ε _

end FanIdentity.Full.GraphNetwork
