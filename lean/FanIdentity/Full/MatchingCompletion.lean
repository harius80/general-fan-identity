import FanIdentity.Full.TargetCoordinates
import FanIdentity.Full.PartitionLimit

noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators Topology
open Filter

theorem forcedWeight_exp {k n : Nat} {α : Fin (k+1) → Nat}
    (hk : 2 ≤ k) (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (score : Black k n → White k n → ℝ) (ε : ℝ) :
    forcedWeight hk hsum (fun b w ↦ Real.exp (score b w / ε)) =
      Real.exp (forcedScore hk hsum score / ε) := by
  classical
  unfold forcedWeight forcedScore
  rw [Finset.sum_div, Real.exp_sum]

/-- Assemble the two independent positive identities through the proved
peeling equivalence. `L` is the common multi-exit path partition function. -/
theorem partition_assembly {k n : Nat} {α : Fin (k+1) → Nat}
    (hk : 2 ≤ k) (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (score : Black k n → White k n → ℝ) (ε X L F R : ℝ)
    (hflag : X = Real.exp (F/ε) * L)
    (hpaths : partitionFunction edge (splitBlack α) (splitWhite α)
      (fun b w ↦ Real.exp (score b w / ε)) = Real.exp (R/ε) * L) :
    X = Real.exp ((F - R + forcedScore hk hsum score)/ε) *
      partitionFunction edge (retainedBlack α) (retainedWhite α)
        (fun b w ↦ Real.exp (score b w / ε)) := by
  have hp := partitionFunction_retained hk hsum (fun b w ↦ Real.exp (score b w / ε))
  rw [forcedWeight_exp] at hp
  have he : Real.exp ((F-R+forcedScore hk hsum score)/ε) * Real.exp (R/ε) =
      Real.exp (F/ε) * Real.exp (forcedScore hk hsum score/ε) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  apply mul_right_cancel₀ (Real.exp_pos (R/ε)).ne'
  calc
    X * Real.exp (R/ε) = Real.exp (F/ε) * (Real.exp (R/ε) * L) := by rw [hflag]; ring
    _ = Real.exp (F/ε) * partitionFunction edge (splitBlack α) (splitWhite α)
      (fun b w ↦ Real.exp (score b w / ε)) := by rw [hpaths]
    _ = Real.exp (F/ε) * (partitionFunction edge (retainedBlack α) (retainedWhite α)
      (fun b w ↦ Real.exp (score b w / ε)) * Real.exp (forcedScore hk hsum score / ε)) := by rw [hp]
    _ = (Real.exp ((F-R+forcedScore hk hsum score)/ε) *
      partitionFunction edge (retainedBlack α) (retainedWhite α)
        (fun b w ↦ Real.exp (score b w / ε))) * Real.exp (R/ε) := by
      calc
        _ = (Real.exp (F/ε) * Real.exp (forcedScore hk hsum score / ε)) *
          partitionFunction edge (retainedBlack α) (retainedWhite α)
            (fun b w ↦ Real.exp (score b w / ε)) := by ring
        _ = (Real.exp ((F-R+forcedScore hk hsum score)/ε) * Real.exp (R/ε)) *
          partitionFunction edge (retainedBlack α) (retainedWhite α)
            (fun b w ↦ Real.exp (score b w / ε)) := by rw [he]
        _ = _ := by ring

def edgeNormalization (m n : Nat) (a : Nat → Nat) (Q : Nat → Nat → ℝ) : ℝ :=
  Q 0 n + (∑ t ∈ Finset.range (m+2), edgePrefix n (a (t+1)) (Q (t+1))) -
    (edgePrefix n n (Q 0) - edgePrefix n (a 0) (Q 0))

def capScore (m n : Nat) (a : Nat → Nat) (H : Nat → Nat → Nat → ℝ) : ℝ :=
  (H 0 (n-a 0) n + H (m+1) (a (m+2)) n) / 2

theorem natPanels_seamCompatible (m : Nat) (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ)
    (hL : ∀ t, t < m+2 → ∀ j, H t 0 j = Q t j)
    (hR : ∀ t, t < m+2 → ∀ j, H t j j = Q (t+1) j) :
    SeamCompatible (natPanels m H) := by
  intro s t hst j
  change H s.val j j = H t.val 0 j
  rw [hR s.val s.isLt, hL t.val t.isLt, hst]

/-- The full outer argument: once the separately constructed flag and
multi-exit path partitions have been identified, the concrete cap-plus-
maximum formula follows, including existence of a maximizing matching. -/
theorem matching_limit_completion (m n : Nat) (a : Nat → Nat)
    (H : Nat → Nat → Nat → ℝ) (Q : Nat → Nat → ℝ)
    (ha : ∀ t, t ≤ m+2 → 1 ≤ a t ∧ a t < n)
    (hab : ∀ t, t < m+2 → a t + a (t+1) ≤ n)
    (hL : ∀ t, t < m+2 → ∀ j, H t 0 j = Q t j)
    (hR : ∀ t, t < m+2 → ∀ j, H t j j = Q (t+1) j)
    (X L : ℝ → ℝ) (value : ℝ)
    (hpositive : ∀ ε, 0 < ε → 0 < X ε)
    (hflag : ∀ ε, 0 < ε → X ε = Real.exp (edgeNormalization m n a Q / ε) * L ε)
    (hpaths : ∀ ε, 0 < ε →
      partitionFunction (@edge (m+2) n) (splitBlack (natTarget m a)) (splitWhite (natTarget m a))
        (fun b w ↦ Real.exp (rawEdgeScore (natPanels m H) b w / ε)) =
      Real.exp (referenceScore (n := n) (natPanels m H) / ε) * L ε)
    (hlimit : Tendsto (fun ε ↦ ε * Real.log (X ε)) (𝓝[>] (0 : ℝ)) (𝓝 value)) :
    ∃ M : RetainedMatchings (n := n) (natTarget m a),
      (∀ N : RetainedMatchings (n := n) (natTarget m a),
        matchingScore (symmetricEdgeScore (natPanels m H)) N ≤
        matchingScore (symmetricEdgeScore (natPanels m H)) M) ∧
      value = capScore m n a H + matchingScore (symmetricEdgeScore (natPanels m H)) M := by
  classical
  have hk : 2 ≤ m+2 := by omega
  have hsum : ∀ t : Fin (m+2), leftAlpha (natTarget m a) t + rightAlpha (natTarget m a) t ≤ n := by
    intro t
    exact hab t.val t.isLt
  have hn := actual_graph_normalization m n a H Q ha hab hsum hL hR
  change capScore m n a H + retainedPotentialTotal (n := n) (natTarget m a) (natPanels m H) +
    referenceScore (n := n) (natPanels m H) -
    forcedScore hk hsum (rawEdgeScore (natPanels m H)) = edgeNormalization m n a Q at hn
  have hid : ∀ ε, 0 < ε → X ε =
      Real.exp ((capScore m n a H + retainedPotentialTotal (n := n) (natTarget m a) (natPanels m H))/ε) *
        ∑ M : RetainedMatchings (n := n) (natTarget m a),
          Real.exp (matchingScore (rawEdgeScore (natPanels m H)) M / ε) := by
    intro ε hε
    have h := partition_assembly hk hsum (rawEdgeScore (natPanels m H)) ε (X ε) (L ε)
      (edgeNormalization m n a Q) (referenceScore (n := n) (natPanels m H))
      (hflag ε hε) (hpaths ε hε)
    have hnorm : edgeNormalization m n a Q - referenceScore (n := n) (natPanels m H) +
      forcedScore hk hsum (rawEdgeScore (natPanels m H)) = capScore m n a H +
      retainedPotentialTotal (n := n) (natTarget m a) (natPanels m H) := by linarith
    rw [hnorm, partitionFunction_exp] at h
    exact h
  obtain ⟨M, hmax, heq⟩ := finite_partition_limit
    (fun M : RetainedMatchings (n := n) (natTarget m a) ↦ matchingScore (rawEdgeScore (natPanels m H)) M)
    X (capScore m n a H + retainedPotentialTotal (n := n) (natTarget m a) (natPanels m H))
    value hpositive hid hlimit
  have hc := natPanels_seamCompatible m H Q hL hR
  refine ⟨M, ?_, ?_⟩
  · intro N
    rw [retained_matching_gauge _ _ hc, retained_matching_gauge _ _ hc]
    linarith [hmax N]
  · rw [retained_matching_gauge _ _ hc]
    linarith

end FanIdentity.Full
