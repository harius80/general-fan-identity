import FanIdentity.Full.Peeling
import FanIdentity.Tropicalization
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators Topology
open Filter

/-- Edge Boltzmann weights give the Boltzmann weight of the actual matching
score, by multiplying over its matched edges. -/
theorem matchingWeight_exp {B W : Type*} [Fintype B]
    {E : B → W → Prop} {PB : B → Prop} {PW : W → Prop}
    (score : B → W → ℝ) (ε : ℝ) (M : Matchings E PB PW) :
    matchingWeight (fun b w ↦ Real.exp (score b w / ε)) M =
      Real.exp (matchingScore score M / ε) := by
  classical
  unfold matchingWeight matchingScore
  rw [Finset.sum_div, Real.exp_sum]

/-- The actual dimer partition function is a finite exponential sum. -/
theorem partitionFunction_exp {B W : Type*} [Fintype B] [Fintype W]
    (E : B → W → Prop) (PB : B → Prop) (PW : W → Prop)
    (score : B → W → ℝ) (ε : ℝ) :
    partitionFunction E PB PW (fun b w ↦ Real.exp (score b w / ε)) =
      ∑ M : Matchings E PB PW, Real.exp (matchingScore score M / ε) := by
  classical
  unfold partitionFunction
  apply Finset.sum_congr rfl
  intro M hM
  exact matchingWeight_exp score ε M

/-- A positive partition identity proves nonemptiness and identifies its
zero-temperature limit with an attained maximum. The partition identity is
an explicit input to this general analytic lemma, to be supplied by the
separately proved flag/path/matching calculation. -/
theorem finite_partition_limit {ι : Type*} [Fintype ι]
    (score : ι → ℝ) (X : ℝ → ℝ) (normalization value : ℝ)
    (hpositive : ∀ ε, 0 < ε → 0 < X ε)
    (hidentity : ∀ ε, 0 < ε → X ε = Real.exp (normalization / ε) *
      ∑ i, Real.exp (score i / ε))
    (hlimit : Tendsto (fun ε ↦ ε * Real.log (X ε))
      (𝓝[>] (0 : ℝ)) (𝓝 value)) :
    ∃ i₀, (∀ i, score i ≤ score i₀) ∧ value = normalization + score i₀ := by
  classical
  have hnonempty : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    have he : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    have h := hpositive 1 (by norm_num)
    rw [hidentity 1 (by norm_num), he] at h
    simp at h
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image Finset.univ score hnonempty
  refine ⟨i₀, (fun i ↦ hmax i (Finset.mem_univ i)), ?_⟩
  have hs := FanIdentity.softMaximum_tendsto Finset.univ score (score i₀) hmax ⟨i₀, hi₀, rfl⟩
  have ht : Tendsto (fun ε ↦ ε * Real.log (X ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (normalization + score i₀)) := by
    apply (tendsto_const_nhds.add hs).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hsum : 0 < ∑ i : ι, Real.exp (score i / ε) := by
      apply Finset.sum_pos (fun i hi ↦ Real.exp_pos _) hnonempty
    rw [hidentity ε hε, Real.log_mul (Real.exp_pos _).ne' hsum.ne', Real.log_exp]
    dsimp [FanIdentity.softMaximum]
    have he : ε ≠ 0 := ne_of_gt hε
    field_simp
  exact tendsto_nhds_unique hlimit ht

end FanIdentity.Full
