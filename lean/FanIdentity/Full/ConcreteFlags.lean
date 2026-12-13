import FanIdentity.Full.FanSeedCoordinates
import FanIdentity.Full.FrameSeeds
import FanIdentity.Full.SignedFlagReduction
import FanIdentity.Full.NetworkFrames

namespace FanIdentity.Full

open scoped BigOperators
open Matrix FlagDeterminants TriangularNetwork

/-- The signed reverse-coordinate frame at physical vertex zero. -/
def signedApexFrame (n : Nat) (r : Nat) (c : Fin n) : ℝ :=
  if c.val + r + 1 = n then (-1 : ℝ) ^ c.val else 0

/-- All literal frames in their physical order: the signed apex frame,
the identity, and successive products of the normalized path matrices. -/
noncomputable def concreteFrames (k n : Nat) (x : Nat → Nat → Nat → ℝˣ) :
    Fin (k + 2) → Nat → Fin n → ℝ :=
  Fin.cases (signedApexFrame n)
    (fun t : Fin (k + 1) => matrixRows (frame (fun t => normalizedPanel n (x t)) t.val))

/-- The fully concrete flag solution built from the actual triangular
path networks, with the boundary normalization from the paper. -/
noncomputable def concreteFlag (k n : Nat) (x : Nat → Nat → Nat → ℝˣ)
    (Q : Nat → Nat → ℝˣ) : IntegerPoint → ℝ :=
  integerFlag (concreteFrames k n x) (fun u => (Q 0 (n - u) : ℝ)) 0

theorem concreteFlag_relations (k n : Nat) (x : Nat → Nat → Nat → ℝˣ)
    (Q : Nat → Nat → ℝˣ) :
    SatisfiesPositiveFanRelations (k + 2) n (concreteFlag k n x Q) :=
  integerFlag_positiveFanRelations_all_sizes _ _ _

/-- Exact evaluation on every individual fan triangle. The two input
compatibilities are just equality of the panel values along their seams.
All chamber-minor and signed-apex determinant identities are proved. -/
theorem concreteFlag_triangle {k n : Nat} (x : Nat → Nat → Nat → ℝˣ)
    (Q : Nat → Nat → ℝˣ)
    (hleft : ∀ t j, j ≤ n → x t 0 j = Q t j)
    (hright : ∀ t j, j ≤ n → x t j j = Q (t + 1) j)
    {q : IntegerPoint} (hq : OnSimplex (k + 2) n q) (a : Fin k)
    (hs : ∀ i, i ≠ 0 → i ≠ a.val + 1 → i ≠ a.val + 2 → q i = 0) :
    concreteFlag k n x Q q =
      (x a.val (q (a.val + 2)).toNat
        ((q (a.val + 1)).toNat + (q (a.val + 2)).toNat) : ℝ) := by
  let l := (q (a.val + 1)).toNat
  let r := (q (a.val + 2)).toNat
  let u := (q 0).toNat
  have hn : n = l + r + u := fanSeed_mass hq a hs
  subst n
  let A := fun t => normalizedPanel (l + r + u) (x t)
  have hA : ∀ t, UpperTriangular (A t) := fun t => normalizedPanel_upperTriangular _ (x t)
  have hdet := flagDet_signed_frame_reduction (j := l + r) (u := u)
    (concreteFrames k (l + r + u) x) (pointCounts (k + 2) q) rfl
    (by intro row c hrow; rfl)
  unfold concreteFlag integerFlag weightedFlagDet
  change (Q 0 (l + r + u - u) : ℝ) *
    flagDet (concreteFrames k (l + r + u) x) (pointCounts (k + 2) q) = _
  rw [Nat.add_sub_cancel, hdet, fanSeed_tail_counts a hs]
  change (Q 0 (l + r) : ℝ) *
    flagDet (fun t : Fin (k + 1) => framePrefixes A (l + r) (by omega) t.val)
      (fun t => if t = a.castSucc then l else if t = a.succ then r else 0) = _
  exact frame_seed_evaluation A hA (by omega) a.castSucc a.succ rfl
    (fun t => (Q t (l + r) : ℝ))
    (fun t => panel_principal_cleared x Q hleft hright t (l + r) (by omega))
    (x a.val r (l + r) : ℝ)
    (panel_chamber_cleared x Q hleft a.val l r (by omega))

/-- Positive panel values force positivity of the full concrete flag
solution at every simplex site, rather than merely on the fan. -/
theorem concreteFlag_positive {k n : Nat} (hk : 1 ≤ k)
    (x : Nat → Nat → Nat → ℝˣ) (Q : Nat → Nat → ℝˣ)
    (hleft : ∀ t j, j ≤ n → x t 0 j = Q t j)
    (hright : ∀ t j, j ≤ n → x t j j = Q (t + 1) j)
    (hpos : ∀ t i j, t < k → i ≤ j → j ≤ n → 0 < (x t i j : ℝ))
    {q : IntegerPoint} (hq : OnSimplex (k + 2) n q) :
    0 < concreteFlag k n x Q q := by
  apply integerFlag_positive _ _ _ _ hq
  intro p hp hs
  obtain ⟨a, ha⟩ := fanSeed_supported_triangle hk hp hs
  change 0 < concreteFlag k n x Q p
  rw [concreteFlag_triangle x Q hleft hright hp a ha]
  apply hpos _ _ _ a.isLt (by omega)
  have := fanSeed_mass hp a ha
  omega

/-- At an opposite-face point the signed apex contributes no rows. -/
theorem concreteFlag_opposite_face {k n : Nat} (x : Nat → Nat → Nat → ℝˣ)
    (Q : Nat → Nat → ℝˣ) (q : IntegerPoint) (hzero : q 0 = 0) :
    concreteFlag k n x Q q = (Q 0 n : ℝ) *
      flagDet (fun t : Fin (k + 1) =>
        matrixRows (frame (fun t => normalizedPanel n (x t)) t.val))
        (fun t : Fin (k + 1) => (q (t.val + 1)).toNat) := by
  have hdet := flagDet_signed_frame_reduction (j := n) (u := 0)
    (concreteFrames k n x) (pointCounts (k + 2) q)
    (by simp [pointCounts, hzero]) (by intro row c hr; omega)
  unfold concreteFlag integerFlag weightedFlagDet
  change (Q 0 (n - (q 0).toNat) : ℝ) * _ = _
  rw [hzero]
  simp only [Int.toNat_zero, Nat.sub_zero]
  rw [hdet]
  rfl

/-- The actual opposite-face flag determinant has exactly the diagonal
factor `E` and the ungauged multi-exit path determinant stated in the paper. -/
theorem concreteFlag_target_extraction {k l r : Nat}
    (x : Nat → Nat → Nat → ℝˣ) (Q : Nat → Nat → ℝˣ)
    (hleft : ∀ t j, j ≤ l + r → x t 0 j = Q t j)
    (hright : ∀ t j, j ≤ l + r → x t j j = Q (t + 1) j)
    (q : IntegerPoint) (hzero : q 0 = 0)
    (a : Fin (k + 1) → Nat)
    (ha : ∀ t : Fin (k + 1), (q (t.val + 1)).toNat = a t)
    (ha0 : a 0 = l) (hasum : ∑ t : Fin k, a t.succ = r) :
    concreteFlag k (l + r) x Q q = (Q 0 (l + r) : ℝ) *
      ((∏ t : Fin k, ∏ b : Fin (a t.succ), (Q (t.val + 1) (b.val + 1) : ℝ)) /
        (∏ c : Fin r, (Q 0 (l + c.val + 1) : ℝ))) *
      flagDet (fun (t : Fin k) b (c : Fin r) =>
        matrixRows (frame (fun t => panelMatrix (l + r) (x t)) (t.val + 1))
          b (Fin.natAdd l c)) (fun t => a t.succ) := by
  rw [concreteFlag_opposite_face x Q q hzero]
  have ha' : (fun t : Fin (k + 1) => (q (t.val + 1)).toNat) = a := funext ha
  rw [ha']
  have hA : (fun t => normalizedPanel (l + r) (x t)) =
      gaugedTransition (fun t => panelMatrix (l + r) (x t))
        (fun t i => (Q t (i.val + 1) : ℝ)) := by
    funext t
    exact normalizedPanel_eq_gaugedTransition x Q hleft hright t
  rw [hA, weighted_frame_target_extraction _ _ (fun t i => Units.ne_zero _) a ha0 hasum]
  congr 2
  apply congrArg₂ HDiv.hDiv
  · apply Finset.prod_congr rfl
    intro t ht
    apply Finset.prod_congr rfl
    intro b hb
    have hle : a t.succ ≤ r := by
      rw [← hasum]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (a i.succ)) (Finset.mem_univ t)
    simp [extendedDiagonal, show b.val < l + r by have := b.isLt; omega]
  · rfl

end FanIdentity.Full
