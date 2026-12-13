import FanIdentity.Full.SweepSum
import FanIdentity.Full.ExponentialFlags

set_option autoImplicit false
noncomputable section

namespace FanIdentity.Full.SweepNetwork

open SweepPaths PathDeterminants
open scoped BigOperators

variable {m : ℕ} (D A : Fin m → Prop) [DecidablePred D] [DecidablePred A]
variable (E : Fin m → Fin m → Prop) [DecidableRel E]
variable (w : Fin m → Fin m → ℝ) (ε : ℝ)

def exponentialWeights : Fin m → Fin m → ℝˣ := fun u v => expUnit (w u v / ε)

theorem chip_exp_step (hw : ∀ v, w v v = 0)
    (H : History D A) (hH : Legal D A E H) (t : ℕ) (s : Sources D A) :
    chip E (exponentialWeights w ε) t (H.state t s) (H.state (t+1) s) =
      Real.exp (w (H.state t s) (H.state (t+1) s) / ε) := by
  by_cases he : H.state t s = H.state (t+1) s
  · simp [chip,he,hw]
  · have ht : (H.state t s).val = t := by
      rcases H.step t s with hs | hm
      · exact False.elim (he hs.symm)
      · exact hm.1
    have hedge := hH t s (Ne.symm he)
    simp only [chip,if_neg he,ht,hedge,and_self,if_true,exponentialWeights,expUnit_coe]

/-- Exact exponential weight preservation for every concrete legal history,
including arbitrary fixed-point reference dimers in its reconstructed flow. -/
theorem historyTrace_exp_weight (hw : ∀ v, w v v = 0)
    (H : History D A) (hH : Legal D A E H) :
    historyWeight (layers E (exponentialWeights w ε)) (historyTrace D A H) =
      Real.exp ((∑ v : {v // D v}, w v.val (H.reconstruct v).val) / ε) := by
  rw [historyTrace_weight]
  simp_rw [chip_exp_step D A E w ε hw H hH]
  simp_rw [←Real.exp_sum]
  congr 1
  have hs := sweep_score D A H.reconstruct H.reconstruct_forward w hw
  simp only [H.sweep_reconstruct] at hs
  rw [←hs,Fin.sum_univ_eq_sum_range
    (fun t => ∑ s : Sources D A, w (H.state t s) (H.state (t+1) s)) m]
  simp only [div_eq_mul_inv,Finset.sum_mul]

end FanIdentity.Full.SweepNetwork
