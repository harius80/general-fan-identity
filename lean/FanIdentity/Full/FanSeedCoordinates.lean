import FanIdentity.Full.IntegerFlags

namespace FanIdentity.Full

open scoped BigOperators

/-- Every seed lies on one of the literal fan triangles, including seeds on
their common boundaries and the apex itself. -/
theorem fanSeed_supported_triangle {k : Nat} (hk : 1 ≤ k)
    {n : Int} {q : IntegerPoint} (hq : OnSimplex (k + 2) n q)
    (hs : IsFanSeed q) :
    ∃ a : Fin k, ∀ i, i ≠ 0 → i ≠ a.val + 1 → i ≠ a.val + 2 → q i = 0 := by
  obtain ⟨u, v, huv, hs⟩ := hs
  by_cases hu : u ≤ 1
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro i hi hi1 hi2
    dsimp only at hi1 hi2
    apply hs i hi
    right
    omega
  · by_cases huk : u ≤ k
    · refine ⟨⟨u - 1, by omega⟩, ?_⟩
      intro i hi hi1 hi2
      dsimp only at hi1 hi2
      apply hs i hi
      omega
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      intro i hi hi1 hi2
      dsimp only at hi1 hi2
      by_cases hid : k + 2 ≤ i
      · exact hq.2.1 i hid
      · apply hs i hi
        left
        omega

/-- Finite prefix counts on a fan triangle have precisely two possibly
nonzero entries after the signed apex frame. -/
theorem fanSeed_tail_counts {k : Nat} {q : IntegerPoint} (a : Fin k)
    (hs : ∀ i, i ≠ 0 → i ≠ a.val + 1 → i ≠ a.val + 2 → q i = 0) :
    (fun t : Fin (k + 1) => pointCounts (k + 2) q t.succ) =
      (fun t => if t = a.castSucc then (q (a.val + 1)).toNat
        else if t = a.succ then (q (a.val + 2)).toNat else 0) := by
  funext t
  simp only [pointCounts, Fin.val_succ]
  split_ifs with h1 h2
  · subst t; rfl
  · subst t; rfl
  · have h1' : t.val + 1 ≠ a.val + 1 := by
      intro he; apply h1; apply Fin.ext; simpa using he
    have h2' : t.val + 1 ≠ a.val + 2 := by
      intro he; apply h2; apply Fin.ext; simp; omega
    rw [hs (t.val + 1) (by omega) h1' h2']
    rfl

/-- The three counts in a fan triangle add to the simplex size. -/
theorem fanSeed_mass {k n : Nat} {q : IntegerPoint}
    (hq : OnSimplex (k + 2) n q) (a : Fin k)
    (hs : ∀ i, i ≠ 0 → i ≠ a.val + 1 → i ≠ a.val + 2 → q i = 0) :
    n = (q (a.val + 1)).toNat + (q (a.val + 2)).toNat + (q 0).toNat := by
  have hsum : ∑ t : Fin (k + 2), pointCounts (k + 2) q t = n := by
    have hc := counts_sum_cast (d := k + 2) q hq.1
    rw [Fin.sum_univ_eq_sum_range, hq.2.2] at hc
    omega
  rw [Fin.sum_univ_succ, fanSeed_tail_counts a hs] at hsum
  have hab : a.castSucc ≠ a.succ := by
    intro he
    have := congrArg Fin.val he
    simp at this
  have hsplit : (fun t : Fin (k + 1) =>
      if t = a.castSucc then (q (a.val + 1)).toNat
      else if t = a.succ then (q (a.val + 2)).toNat else 0) =
      (fun t => (if t = a.castSucc then (q (a.val + 1)).toNat else 0) +
        (if t = a.succ then (q (a.val + 2)).toNat else 0)) := by
    funext t
    split_ifs <;> subst_vars <;> simp_all
  rw [hsplit, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  change (q 0).toNat + ((q (a.val + 1)).toNat + (q (a.val + 2)).toNat) = n at hsum
  omega

/-- Physical coordinates of a panel point, with panel coordinates
`0 ≤ i ≤ j ≤ n`: its three barycentric entries are `n-j,j-i,i`. -/
def fanPanelPoint (n t i j : Nat) : IntegerPoint :=
  fun c => if c = 0 then (n - j : Nat)
    else if c = t + 1 then (j - i : Nat)
    else if c = t + 2 then (i : Int) else 0

/-- The radial edge from the apex to physical vertex `t+1`. -/
def fanSpokePoint (n t j : Nat) : IntegerPoint :=
  fun c => if c = 0 then (n - j : Nat) else if c = t + 1 then (j : Int) else 0

theorem fanPanelPoint_left (n t j : Nat) :
    fanPanelPoint n t 0 j = fanSpokePoint n t j := by
  funext c
  simp only [fanPanelPoint, fanSpokePoint, Nat.sub_zero, Nat.cast_zero]
  split_ifs <;> rfl

theorem fanPanelPoint_right (n t j : Nat) :
    fanPanelPoint n t j j = fanSpokePoint n (t + 1) j := by
  funext c
  simp only [fanPanelPoint, fanSpokePoint, Nat.sub_self, Nat.cast_zero]
  split_ifs <;> first | rfl | omega

/-- The sparse seed coordinates agree with the literal panel coordinate map. -/
theorem fanSeed_eq_panelPoint {k n : Nat} {q : IntegerPoint}
    (hq : OnSimplex (k + 2) n q) (a : Fin k)
    (hs : ∀ i, i ≠ 0 → i ≠ a.val + 1 → i ≠ a.val + 2 → q i = 0) :
    q = fanPanelPoint n a.val (q (a.val + 2)).toNat
      ((q (a.val + 1)).toNat + (q (a.val + 2)).toNat) := by
  have hm := fanSeed_mass hq a hs
  funext c
  simp only [fanPanelPoint]
  split_ifs with h0 h1 h2
  · subst c
    have hc := Int.toNat_of_nonneg (hq.1 0)
    omega
  · subst c
    have hc := Int.toNat_of_nonneg (hq.1 (a.val + 1))
    omega
  · subst c
    exact (Int.toNat_of_nonneg (hq.1 (a.val + 2))).symm
  · exact hs c h0 h1 h2

end FanIdentity.Full
