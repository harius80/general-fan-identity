import FanIdentity.Full.TropicalExistence
import FanIdentity.Full.MatchingCompletion

/-! The symmetric matching scores use only genuine triangular seed values. -/
noncomputable section
set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators

theorem symmetricEdgeScore_congr {k n : Nat} (H K : PanelHeights k)
    (h : ∀ t i j, i≤j → j≤n → H t i j=K t i j)
    {b : Black k n} {w : White k n}
    (hb : b.2.1.val≤b.2.2.val)
    (hw : match w with | .inl (_,i,j) => i.val<j.val | .inr _ => True)
    (he : edge b w) : symmetricEdgeScore H b w=symmetricEdgeScore K b w := by
  rcases b with ⟨t,i,j⟩
  have hin := i.isLt
  have hjn := j.isLt
  cases w with
  | inl d =>
    rcases d with ⟨s,r,l⟩
    obtain ⟨ht,he⟩ := he
    subst s
    rcases he with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · have hir : r=i := Fin.ext hi
      have hlj : l=j := Fin.ext hj
      subst r
      subst l
      have hij : i.val<j.val := hw
      simp only [symmetricEdgeScore,show j.val≠j.val+1 by omega,if_false,ite_true]
      rw [h t i.val (j.val+1) (by omega) (by omega),
        h t (i.val+1) j.val (by omega) (by omega),
        h t i.val j.val (by omega) (by omega),
        h t (i.val+1) (j.val+1) (by omega) (by omega)]
    · have hlj : l=j := Fin.ext hj
      subst l
      have hri : r≠i := by intro heq; have := congrArg Fin.val heq; omega
      simp only [symmetricEdgeScore,show j.val≠j.val+1 by omega,if_false,if_neg hri]
      rw [h t r.val j.val (by dsimp only at hb; omega) (by omega),
        h t (i.val+1) (j.val+1) (by dsimp only at hb; omega) (by omega),
        h t i.val j.val hb (by omega),
        h t i.val (j.val+1) (by dsimp only at hb; omega) (by omega)]
    · simp [symmetricEdgeScore,hj]
  | inr c =>
    rcases c with ⟨s,l⟩
    have hln := l.isLt
    simp only [symmetricEdgeScore]
    split_ifs <;>
      first
      | rw [h t l.val (l.val+1) (by omega) (by omega),
          h t (l.val+1) (l.val+1) (by omega) (by omega)]
      | rw [h t 1 (l.val+1) (by omega) (by omega),
          h t 0 (l.val+1) (by omega) (by omega)]

theorem retained_matchingScore_congr {k n : Nat} (α : Fin (k+1) → Nat)
    (H K : PanelHeights k) (h : ∀ t i j, i≤j → j≤n → H t i j=K t i j)
    (M : RetainedMatchings (n:=n) α) :
    matchingScore (symmetricEdgeScore H) M=matchingScore (symmetricEdgeScore K) M := by
  classical
  apply Finset.sum_congr rfl
  intro b hb
  apply symmetricEdgeScore_congr H K h b.property.1 _ (M.property b)
  have hw := (M.val b).property
  cases hwv : (M.val b).val with
  | inl d =>
    rw [hwv] at hw
    exact hw.1
  | inr c => trivial

theorem tropicalExtension_matchingScore (m n : Nat) (a : Nat → Nat)
    (h : IntegerPoint → ℝ) (M : RetainedMatchings (n:=n) (natTarget m a)) :
    matchingScore (symmetricEdgeScore
      (natPanels m (fun t i j => tropicalExtension (m+2) n h (fanPanelPoint n t i j)))) M =
    matchingScore (symmetricEdgeScore
      (natPanels m (fun t i j => h (fanPanelPoint n t i j)))) M := by
  apply retained_matchingScore_congr
  intro t i j hi hj
  exact tropicalExtension_panel (by omega) h t.isLt hi hj

theorem tropicalExtension_capScore (m n : Nat) (a : Nat → Nat)
    (h : IntegerPoint → ℝ) (ha : a (m+2)≤n) :
    capScore m n a (fun t i j => tropicalExtension (m+2) n h (fanPanelPoint n t i j)) =
    capScore m n a (fun t i j => h (fanPanelPoint n t i j)) := by
  unfold capScore
  dsimp only
  rw [tropicalExtension_panel (k:=m+2) (n:=n) (t:=0) (i:=n-a 0) (j:=n)
      (by omega) h (by omega) (by omega) (by omega),
    tropicalExtension_panel (k:=m+2) (n:=n) (t:=m+1) (i:=a (m+2)) (j:=n)
      (by omega) h (by omega) ha (by omega)]

end FanIdentity.Full
