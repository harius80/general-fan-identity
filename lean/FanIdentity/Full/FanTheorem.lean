import FanIdentity.Full.PathPartition
import FanIdentity.Full.MultidimensionalRecurrence
import FanIdentity.Full.SeedScores
import FanIdentity.Full.ApexTranslation
import FanIdentity.Full.RetainedMerge

/-!
# The complete arbitrary-fan matching theorem

The target coordinates are positive and sum to the panel size. There are
`m+2` panels, so `m` ranges over every natural number and covers every
number of panels at least two. `FanFormula` uses the literal retained
split graph and the independently defined symmetric rhombus/singleton
scores. No path, determinant, matching-existence, or normalization
identity is a hypothesis of the theorems in this module.
-/
set_option autoImplicit false
noncomputable section
namespace FanIdentity.Full
open scoped BigOperators

/-- The stated half-cap plus maximum formula, with an actual maximizing
perfect matching. Its existence also proves the tiling set is nonempty. -/
def FanFormula (m n : Nat) (a : Nat → Nat) (seed : IntegerPoint → ℝ)
    (value : ℝ) : Prop :=
  ∃ M : RetainedMatchings (n:=n) (natTarget m a),
    (∀ N : RetainedMatchings (n:=n) (natTarget m a),
      matchingScore (symmetricEdgeScore
        (natPanels m (fun t i j => seed (fanPanelPoint n t i j)))) N ≤
      matchingScore (symmetricEdgeScore
        (natPanels m (fun t i j => seed (fanPanelPoint n t i j)))) M) ∧
    value = capScore m n a (fun t i j => seed (fanPanelPoint n t i j)) +
      matchingScore (symmetricEdgeScore
        (natPanels m (fun t i j => seed (fanPanelPoint n t i j)))) M

/-- The fan theorem for a solution of the determining sweep. The entire
finite matching/path identity is proved and instantiated here. -/
theorem general_fan_identity_sweep (m n : Nat) (a : Nat → Nat)
    (h : IntegerPoint → ℝ)
    (hsum : (∑ i ∈ Finset.range (m+3), a i)=n)
    (hapos : ∀ i, i≤m+2 → 1≤a i)
    (hh : SatisfiesFanSweep (m+4) n tropicalCombine h) :
    FanFormula m n a h (h (targetPoint (m+2) a)) := by
  exact fan_identity_of_path_partition m n a h hsum hapos hh
    (fun ε _ => fan_path_partition m n a h hsum (hapos 0 (by omega)) ε)

/-- The full general fan identity for an ordinary multidimensional
octahedron-recurrence solution. All ordered octahedron relations have
their usual meaning; no specialized network assumption is required. -/
theorem general_fan_identity (m n : Nat) (a : Nat → Nat)
    (h : IntegerPoint → ℝ)
    (hsum : (∑ i ∈ Finset.range (m+3), a i)=n)
    (hapos : ∀ i, i≤m+2 → 1≤a i)
    (hh : SatisfiesTropicalOctahedra (m+4) n h) :
    FanFormula m n a h (h (targetPoint (m+2) a)) :=
  general_fan_identity_sweep m n a h hsum hapos (tropicalOctahedra_sweep hh)

/-- The theorem from arbitrary real seed data. The recurrence extension
is constructed, not assumed to exist; every displayed score and cap
uses the original seed heights. No hive inequalities are imposed. -/
theorem general_fan_identity_from_seed_data (m n : Nat) (a : Nat → Nat)
    (seed : IntegerPoint → ℝ)
    (hsum : (∑ i ∈ Finset.range (m+3), a i)=n)
    (hapos : ∀ i, i≤m+2 → 1≤a i) :
    FanFormula m n a seed (tropicalExtension (m+2) n seed (targetPoint (m+2) a)) := by
  obtain ⟨M,hmax,hvalue⟩ := general_fan_identity_sweep m n a
    (tropicalExtension (m+2) n seed) hsum hapos
    (tropicalExtension_sweep (by omega) seed)
  refine ⟨M,?_,?_⟩
  · intro N
    simpa only [tropicalExtension_matchingScore] using hmax N
  · have ha : a (m+2)≤n :=
      (target_coordinate_bounds (m+2) n a (by omega) hsum hapos (m+2) (by omega)).2.le
    simpa only [tropicalExtension_capScore m n a seed ha,
      tropicalExtension_matchingScore] using hvalue

/-- The complete existence statement: arbitrary real fan data have a
full multidimensional recurrence extension, with the claimed matching
formula and the original values on every seed site. -/
theorem fan_extension_and_matching_formula (m n : Nat) (a : Nat → Nat)
    (seed : IntegerPoint → ℝ)
    (hsum : (∑ i ∈ Finset.range (m+3), a i)=n)
    (hapos : ∀ i, i≤m+2 → 1≤a i) :
    ∃ H : IntegerPoint → ℝ,
      SatisfiesTropicalOctahedra (m+4) n H ∧
      (∀ q, OnSimplex (m+4) n q → IsFanSeed q → H q=seed q) ∧
      FanFormula m n a seed (H (targetPoint (m+2) a)) := by
  refine ⟨tropicalExtension (m+2) n seed,tropicalExtension_allOctahedra (by omega) seed,?_,
    general_fan_identity_from_seed_data m n a seed hsum hapos⟩
  intro q hq hs
  exact tropicalExtension_seed (by omega) seed hq hs

/-- A positive apex coordinate is handled by the proved translation of
the restricted simplex. The formula is evaluated on translated panels
at the reduced size n, with the target shifted by s e₀. -/
theorem general_fan_identity_positive_apex (m n s : Nat) (a : Nat → Nat)
    (h : IntegerPoint → ℝ)
    (hsum : (∑ i ∈ Finset.range (m+3), a i)=n)
    (hapos : ∀ i, i≤m+2 → 1≤a i)
    (hh : SatisfiesTropicalOctahedra (m+4) (n+s) h) :
    FanFormula m n a (fun q => h (shiftApex s q))
      (h (shiftApex s (targetPoint (m+2) a))) := by
  apply general_fan_identity_sweep m n a (fun q => h (shiftApex s q)) hsum hapos
  exact fanSweep_shiftApex tropicalCombine h (by omega) (by omega)
    (tropicalOctahedra_sweep hh)

/-- The seam-merged graph G_p in the manuscript also has a perfect
matching. The split-to-merged construction is explicit and proved. -/
theorem general_fan_merged_graph_nonempty (m n : Nat) (a : Nat → Nat)
    (hsum : (∑ i ∈ Finset.range (m+3), a i)=n)
    (hapos : ∀ i, i≤m+2 → 1≤a i) :
    Nonempty (RetainedMerge.MergedMatchings (n:=n) (α:=natTarget m a)
      (fun t => hapos t.val (by have := t.isLt; omega))) := by
  apply RetainedMerge.merged_nonempty
  obtain ⟨M,_,_⟩ := general_fan_identity_from_seed_data m n a (fun _ => 0) hsum hapos
  exact ⟨M⟩

end FanIdentity.Full
