import FanIdentity.Full.Graph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FanIdentity.Full

section ForcedEdge

variable {B W : Type*}

/-- Perfect matchings on two specified vertex types, with their allowed-edge proof. -/
def LegalEquiv (E : B → W → Prop) := {M : B ≃ W // ∀ b, E b (M b)}

theorem forced_image (E : B → W → Prop) (b₀ : B) (w₀ : W)
    (unique : ∀ b, E b w₀ → b = b₀) (M : LegalEquiv E) : M.val b₀ = w₀ := by
  have h := M.property (M.val.symm w₀)
  rw [M.val.apply_symm_apply] at h
  have he := unique _ h
  simpa only [he] using M.val.apply_symm_apply w₀

def eraseEquiv (M : B ≃ W) (b₀ : B) (w₀ : W) (h : M b₀ = w₀) :
    {b // b ≠ b₀} ≃ {w // w ≠ w₀} :=
  M.subtypeEquiv (by
    intro b
    constructor
    · intro hb hw
      exact hb (M.injective (hw.trans h.symm))
    · intro hw hb
      exact hw (hb ▸ h))

@[simp] theorem eraseEquiv_apply (M : B ≃ W) (b₀ : B) (w₀ : W)
    (h : M b₀ = w₀) (b : {b // b ≠ b₀}) :
    (eraseEquiv M b₀ w₀ h b).val = M b.val := rfl

noncomputable def restoreEquiv (b₀ : B) (w₀ : W)
    (M : {b // b ≠ b₀} ≃ {w // w ≠ w₀}) : B ≃ W := by
  classical
  exact {
    toFun := fun b => if hb : b = b₀ then w₀ else (M ⟨b, hb⟩).val
    invFun := fun w => if hw : w = w₀ then b₀ else (M.symm ⟨w, hw⟩).val
    left_inv := by
      intro b
      by_cases hb : b = b₀
      · subst b
        simp
      · have hw := (M ⟨b, hb⟩).property
        simp only [dif_neg hb, dif_neg hw]
        exact congrArg Subtype.val (M.symm_apply_apply ⟨b, hb⟩)
    right_inv := by
      intro w
      by_cases hw : w = w₀
      · subst w
        simp
      · have hb := (M.symm ⟨w, hw⟩).property
        simp only [dif_neg hw, dif_neg hb]
        exact congrArg Subtype.val (M.apply_symm_apply ⟨w, hw⟩) }

@[simp] theorem restoreEquiv_at_removed (b₀ : B) (w₀ : W)
    (M : {b // b ≠ b₀} ≃ {w // w ≠ w₀}) : restoreEquiv b₀ w₀ M b₀ = w₀ := by
  classical
  simp [restoreEquiv]

@[simp] theorem restoreEquiv_at_kept (b₀ : B) (w₀ : W)
    (M : {b // b ≠ b₀} ≃ {w // w ≠ w₀}) (b : {b // b ≠ b₀}) :
    restoreEquiv b₀ w₀ M b.val = (M b).val := by
  classical
  simp [restoreEquiv, b.property]

/-- Deleting a degree-one white vertex and its black neighbor is a genuine
equivalence of perfect-matching sets, with explicit mutually inverse maps. -/
noncomputable def forcedEdgeEquiv (E : B → W → Prop) (b₀ : B) (w₀ : W)
    (existsEdge : E b₀ w₀) (unique : ∀ b, E b w₀ → b = b₀) :
    LegalEquiv E ≃ LegalEquiv
      (fun (b : {b // b ≠ b₀}) (w : {w // w ≠ w₀}) => E b.val w.val) := by
  classical
  refine {
    toFun := fun M => ⟨eraseEquiv M.val b₀ w₀ (forced_image E b₀ w₀ unique M),
      fun b => M.property b.val⟩
    invFun := fun M => ⟨restoreEquiv b₀ w₀ M.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro b
    by_cases hb : b = b₀
    · subst b
      simpa using existsEdge
    · simpa only [restoreEquiv_at_kept b₀ w₀ M.val ⟨b, hb⟩] using M.property ⟨b, hb⟩
  · intro M
    apply Subtype.ext
    apply Equiv.ext
    intro b
    by_cases hb : b = b₀
    · subst b
      simp [forced_image E b₀ w₀ unique M]
    · exact restoreEquiv_at_kept b₀ w₀ _ ⟨b, hb⟩
  · intro M
    apply Subtype.ext
    apply Equiv.ext
    intro b
    apply Subtype.ext
    exact restoreEquiv_at_kept b₀ w₀ M.val b

end ForcedEdge

/-! The next lemmas prove the local degree-one calculations for the actual
three ordinary adjacencies. Their masks describe previously removed partners
in precisely the orders used in the manuscript. -/

/-- Before processing left-cap edge D(i,j)--U(i+1,j), an upper triangle is
alive if it is not an initially deleted left port or an earlier cap partner. -/
def leftCapAlive (a i j u v : Nat) : Prop :=
  (u = 0 → v < a) ∧
  ¬ (0 < u ∧ a < v - (u - 1) ∧ (u - 1 < i ∨ (u - 1 = i ∧ v < j)))

theorem left_cap_partner_alive (a i j : Nat) (h : a < j - i) :
    leftCapAlive a i j (i + 1) j := by
  unfold leftCapAlive
  omega

/-- Every surviving ordinary neighbor is the prescribed left-cap partner. -/
theorem left_cap_forced (a i j u v : Nat) (hij : i < j)
    (hcap : a < j - i) (huv : u ≤ v)
    (halive : leftCapAlive a i j u v) (hedge : ordinaryAdj u v i j) :
    u = i + 1 ∧ v = j := by
  unfold leftCapAlive ordinaryAdj at *
  omega

/-- Before processing right-cap edge D(i,j)--U(i,j), remove initially
deleted diagonal ports and earlier partners in decreasing-i/increasing-j order. -/
def rightCapAlive (r i j u v : Nat) : Prop :=
  (u = v → u < r) ∧
  ¬ (u < v ∧ r ≤ u ∧ (i < u ∨ (u = i ∧ v < j)))

theorem right_cap_partner_alive (r i j : Nat) (hij : i < j) :
    rightCapAlive r i j i j := by
  unfold rightCapAlive
  omega

theorem right_cap_forced (r i j u v : Nat) (hij : i < j)
    (hcap : r ≤ i) (huv : u ≤ v)
    (halive : rightCapAlive r i j u v) (hedge : ordinaryAdj u v i j) :
    u = i ∧ v = j := by
  unfold rightCapAlive ordinaryAdj at *
  omega

/-- Earlier white partners of a red rectangle, in increasing-i/increasing-j order. -/
def redDownAlive (s u i j r l : Nat) : Prop :=
  ¬ (r < u ∧ 0 < l - r ∧ l - r ≤ s ∧
       (r < i ∨ (r = i ∧ l - 1 < j)))

theorem red_partner_alive (s u i j : Nat) (hij : i ≤ j) :
    redDownAlive s u i j i (j + 1) := by
  unfold redDownAlive
  omega

/-- The actual ordinary-neighbor calculation for a forced red lozenge. -/
theorem red_rectangle_forced (s u i j r l : Nat) (hij : i ≤ j)
    (hi : i < u) (hδ : j - i < s) (hrl : r < l)
    (halive : redDownAlive s u i j r l) (hedge : ordinaryAdj i j r l) :
    r = i ∧ l = j + 1 := by
  unfold redDownAlive ordinaryAdj at *
  omega

/-- At the incoming bank of a red rectangle, every connector is already deleted. -/
theorem red_no_incoming_connector (s i j : Nat) (hi : i = 0)
    (hδ : j - i < s) : ¬ s ≤ j := by omega

/-- At the outgoing bank, every connector is already deleted. -/
theorem red_no_outgoing_connector (u i j : Nat) (hi : i < u)
    (hij : i = j) : ¬ u ≤ j := by omega

/-- The forced red white partner is outside the left cap. -/
theorem red_partner_outside_left_cap (s i j : Nat) (hij : i ≤ j)
    (hδ : j - i < s) : j + 1 - i ≤ s := by omega

/-- The forced red white partner is outside the right cap. -/
theorem red_partner_outside_right_cap (u i : Nat) (hi : i < u) : ¬ u ≤ i := by omega

/-! These induction lemmas apply to the restriction of an actual matching to
one panel. `R u v i j` means that upper triangle U(u,v) is matched to lower
triangle D(i,j). The hypotheses are only incidence, coverage, and uniqueness
properties of a matching; none assumes the asserted forced edges. -/

theorem all_left_caps_forced (n a : Nat) (R : Nat → Nat → Nat → Nat → Prop)
    (hAdj : ∀ u v i j, R u v i j → ordinaryAdj u v i j)
    (hBank : ∀ v i j, R 0 v i j → v < a)
    (hCover : ∀ i j, i < j → j < n → ∃ u v, R u v i j)
    (hUnique : ∀ u v i j r l, R u v i j → R u v r l → i = r ∧ j = l)
    (i j : Nat) (hij : i < j) (hjn : j < n) (hcap : a < j - i) :
    R (i + 1) j i j := by
  have aux : ∀ i, ∀ j, i < j → j < n → a < j - i → R (i + 1) j i j := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hij hjn hcap
      obtain ⟨u, v, huv⟩ := hCover i j hij hjn
      rcases hAdj u v i j huv with h | h | h
      · have hui := h.1.symm
        have hvj := h.2.symm
        subst u
        subst v
        by_cases hi : i = 0
        · subst i
          have := hBank j 0 j huv
          omega
        · have he : i - 1 + 1 = i := by omega
          have hp := ih (i - 1) (by omega) j (by omega) hjn (by omega)
          rw [he] at hp
          have := (hUnique i j i j (i - 1) j huv hp).1
          omega
      · have hui := h.1.symm
        have hvj := h.2.symm
        subst u
        subst v
        exact huv
      · have hui := h.1.symm
        subst u
        by_cases hi : i = 0
        · subst i
          have := hBank v 0 j huv
          omega
        · have he : i - 1 + 1 = i := by omega
          have hp := ih (i - 1) (by omega) v (by omega) (by omega) (by omega)
          rw [he] at hp
          have := (hUnique i v i j (i - 1) v huv hp).1
          omega
  exact aux i j hij hjn hcap

theorem all_right_caps_forced (n r : Nat) (R : Nat → Nat → Nat → Nat → Prop)
    (hAdj : ∀ u v i j, R u v i j → ordinaryAdj u v i j)
    (hUpper : ∀ u v i j, R u v i j → u ≤ v)
    (hBank : ∀ u i j, R u u i j → u < r)
    (hCover : ∀ i j, i < j → j < n → ∃ u v, R u v i j)
    (hUnique : ∀ u v i j s l, R u v i j → R u v s l → i = s ∧ j = l)
    (i j : Nat) (hij : i < j) (hjn : j < n) (hcap : r ≤ i) :
    R i j i j := by
  have aux : ∀ m, ∀ i j, n - i + j = m → i < j → j < n → r ≤ i → R i j i j := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j hm hij hjn hcap
      obtain ⟨u, v, huv⟩ := hCover i j hij hjn
      have hub := hUpper u v i j huv
      rcases hAdj u v i j huv with h | h | h
      · have hui := h.1.symm
        have hvj := h.2.symm
        subst u
        subst v
        exact huv
      · have hui := h.1.symm
        have hvj := h.2.symm
        subst u
        subst v
        by_cases he : i + 1 = j
        · rw [← he] at huv
          have := hBank (i + 1) i (i + 1) huv
          omega
        · have hp := ih (n - (i + 1) + j) (by omega) (i + 1) j rfl
              (by omega) hjn (by omega)
          have := (hUnique (i + 1) j i j (i + 1) j huv hp).1
          omega
      · have hui := h.1.symm
        subst u
        by_cases he : i = v
        · rw [he] at huv
          have := hBank v v j huv
          omega
        · have hp := ih (n - i + v) (by omega) i v rfl (by omega)
              (by omega) hcap
          have := (hUnique i v i j i v huv hp).2
          omega
  exact aux (n - i + j) i j rfl hij hjn hcap

theorem all_red_rectangles_forced (s u : Nat) (R : Nat → Nat → Nat → Nat → Prop)
    (hAdj : ∀ i j r l, R i j r l → ordinaryAdj i j r l)
    (hLower : ∀ i j r l, R i j r l → r < l)
    (hCover : ∀ i j, i ≤ j → i < u → j - i < s → ∃ r l, R i j r l)
    (hUnique : ∀ i j q v r l, R i j r l → R q v r l → i = q ∧ j = v)
    (i j : Nat) (hij : i ≤ j) (hi : i < u) (hδ : j - i < s) :
    R i j i (j + 1) := by
  have aux : ∀ m, ∀ i j, i + j = m → i ≤ j → i < u → j - i < s →
      R i j i (j + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j hm hij hi hδ
      obtain ⟨r, l, hrl⟩ := hCover i j hij hi hδ
      have hrl' := hLower i j r l hrl
      rcases hAdj i j r l hrl with h | h | h
      · have hri := h.1
        have hlj := h.2
        subst r
        subst l
        have hp := ih (i + (j - 1)) (by omega) i (j - 1) rfl
          (by omega) hi (by omega)
        have he : j - 1 + 1 = j := by omega
        rw [he] at hp
        have := (hUnique i j i (j - 1) i j hrl hp).2
        omega
      · have hlj := h.2
        subst l
        have hp := ih (r + (j - 1)) (by omega) r (j - 1) rfl
          (by omega) (by omega) (by omega)
        have he : j - 1 + 1 = j := by omega
        rw [he] at hp
        have := (hUnique i j r (j - 1) r j hrl hp).1
        omega
      · have hri := h.1
        have hlj := h.2
        subst r
        subst l
        exact hrl
  exact aux (i + j) i j rfl hij hi hδ

section ConcreteRelations

variable {k n : Nat} {α : Fin (k + 1) → Nat}

theorem black_label_ext (b c : Black k n) (ht : b.1 = c.1)
    (hi : b.2.1.val = c.2.1.val) (hj : b.2.2.val = c.2.2.val) : b = c := by
  apply Prod.ext ht
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Membership of a particular edge in a concrete split matching. -/
def Matched (M : SplitMatchings (n := n) α) (b : Black k n) (w : White k n) : Prop :=
  ∃ hb : splitBlack α b, (M.val ⟨b, hb⟩).val = w

theorem matched_black_valid (M : SplitMatchings (n := n) α) {b w} (h : Matched M b w) :
    splitBlack α b := h.choose

theorem matched_white_valid (M : SplitMatchings (n := n) α) {b w} (h : Matched M b w) :
    splitWhite α w := by
  obtain ⟨hb, he⟩ := h
  rw [← he]
  exact (M.val ⟨b, hb⟩).property

theorem matched_edge (M : SplitMatchings (n := n) α) {b w} (h : Matched M b w) : edge b w := by
  obtain ⟨hb, he⟩ := h
  rw [← he]
  exact M.property ⟨b, hb⟩

theorem matched_unique_white (M : SplitMatchings (n := n) α) {b w w'}
    (h : Matched M b w) (h' : Matched M b w') : w = w' := by
  obtain ⟨hb, he⟩ := h
  obtain ⟨hb', he'⟩ := h'
  exact he.symm.trans he'

theorem matched_unique_black (M : SplitMatchings (n := n) α) {b b' w}
    (h : Matched M b w) (h' : Matched M b' w) : b = b' := by
  obtain ⟨hb, he⟩ := h
  obtain ⟨hb', he'⟩ := h'
  have hm : M.val ⟨b, hb⟩ = M.val ⟨b', hb'⟩ := Subtype.ext (he.trans he'.symm)
  exact congrArg Subtype.val (M.val.injective hm)

/-- Natural coordinate presentation of the ordinary matched edges in one panel. -/
def panelRelation (M : SplitMatchings (n := n) α) (t : Fin k) (u v i j : Nat) : Prop :=
  ∃ b d : Black k n, Matched M b (.inl d) ∧
    b.1 = t ∧ b.2.1.val = u ∧ b.2.2.val = v ∧
    d.1 = t ∧ d.2.1.val = i ∧ d.2.2.val = j

theorem panelRelation_adj (M : SplitMatchings (n := n) α) (t : Fin k)
    {u v i j} (h : panelRelation M t u v i j) : ordinaryAdj u v i j := by
  obtain ⟨b, d, hm, _, hu, hv, _, hi, hj⟩ := h
  have he := matched_edge M hm
  rcases b with ⟨bt, bi, bj⟩
  rcases d with ⟨dt, di, dj⟩
  dsimp only at hu hv hi hj
  simp only [edge] at he
  simpa only [hu, hv, hi, hj] using he.2

theorem panelRelation_upper (M : SplitMatchings (n := n) α) (t : Fin k)
    {u v i j} (h : panelRelation M t u v i j) : u ≤ v := by
  obtain ⟨b, d, hm, _, hu, hv, _, _, _⟩ := h
  have he := matched_black_valid M hm
  rcases b with ⟨bt, bi, bj⟩
  dsimp only at hu hv
  simp only [splitBlack] at he
  simpa only [hu, hv] using he.1

theorem panelRelation_lower (M : SplitMatchings (n := n) α) (t : Fin k)
    {u v i j} (h : panelRelation M t u v i j) : i < j := by
  obtain ⟨b, d, hm, _, _, _, _, hi, hj⟩ := h
  have he := matched_white_valid M hm
  rcases d with ⟨dt, di, dj⟩
  dsimp only at hi hj
  simp only [splitWhite] at he
  simpa only [hi, hj] using he

theorem panelRelation_white_unique (M : SplitMatchings (n := n) α) (t : Fin k)
    {u v i j r l} (h : panelRelation M t u v i j)
    (h' : panelRelation M t u v r l) : i = r ∧ j = l := by
  obtain ⟨b, d, hm, hbt, hbu, hbv, _, hdi, hdj⟩ := h
  obtain ⟨b', d', hm', hbt', hbu', hbv', _, hdr, hdl⟩ := h'
  have hb : b = b' := black_label_ext _ _ (hbt.trans hbt'.symm)
    (hbu.trans hbu'.symm) (hbv.trans hbv'.symm)
  subst b'
  have hd := Sum.inl.inj (matched_unique_white M hm hm')
  subst d'
  exact ⟨hdi.symm.trans hdr, hdj.symm.trans hdl⟩

theorem panelRelation_black_unique (M : SplitMatchings (n := n) α) (t : Fin k)
    {i j q v r l} (h : panelRelation M t i j r l)
    (h' : panelRelation M t q v r l) : i = q ∧ j = v := by
  obtain ⟨b, d, hm, _, hbi, hbj, hdt, hdr, hdl⟩ := h
  obtain ⟨b', d', hm', _, hbq, hbv, hdt', hdr', hdl'⟩ := h'
  have hd : d = d' := black_label_ext _ _ (hdt.trans hdt'.symm)
    (hdr.trans hdr'.symm) (hdl.trans hdl'.symm)
  subst d'
  have hb := matched_unique_black M hm hm'
  subst b'
  exact ⟨hbi.symm.trans hbq, hbj.symm.trans hbv⟩

theorem panelRelation_covers_lower (M : SplitMatchings (n := n) α) (t : Fin k)
    (i j : Nat) (hij : i < j) (hjn : j < n) :
    ∃ u v, panelRelation M t u v i j := by
  let d : Black k n := (t, ⟨i, by omega⟩, ⟨j, hjn⟩)
  let w : {w // splitWhite α w} := ⟨.inl d, hij⟩
  let b := M.val.symm w
  have hm : Matched M b.val (.inl d) :=
    ⟨b.property, congrArg Subtype.val (M.val.apply_symm_apply w)⟩
  have he := matched_edge M hm
  have ht : b.val.1 = t := he.1
  exact ⟨b.val.2.1.val, b.val.2.2.val, b.val, d, hm, ht, rfl, rfl, rfl, rfl, rfl⟩

theorem panelRelation_left_bank (M : SplitMatchings (n := n) α) (t : Fin k) (ht : t.val = 0)
    {v i j} (h : panelRelation M t 0 v i j) : v < firstAlpha α := by
  obtain ⟨b, d, hm, hbt, hbi, hbj, _, _, _⟩ := h
  have hb := matched_black_valid M hm
  rcases b with ⟨bt, bi, bj⟩
  dsimp only at hbt hbi hbj
  simp only [splitBlack] at hb
  have hp : bt.val = 0 := by simpa only [hbt] using ht
  simpa only [hbj] using hb.2.1 hp hbi

theorem panelRelation_right_bank (M : SplitMatchings (n := n) α) (t : Fin k)
    (ht : t.val + 1 = k) {u i j} (h : panelRelation M t u u i j) : u < lastAlpha α := by
  obtain ⟨b, d, hm, hbt, hbi, hbj, _, _, _⟩ := h
  have hb := matched_black_valid M hm
  rcases b with ⟨bt, bi, bj⟩
  dsimp only at hbt hbi hbj
  simp only [splitBlack] at hb
  have hp : bt.val + 1 = k := by simpa only [hbt] using ht
  have he : bi.val = bj.val := hbi.trans hbj.symm
  simpa only [hbj] using hb.2.2 hp he

/-- Every legal matching of the concrete split fan contains every left cap edge. -/
theorem split_matching_contains_left_caps (M : SplitMatchings (n := n) α) (t : Fin k)
    (ht : t.val = 0) (i j : Nat) (hij : i < j) (hjn : j < n)
    (hcap : firstAlpha α < j - i) : panelRelation M t (i + 1) j i j := by
  apply all_left_caps_forced n (firstAlpha α) (panelRelation M t)
  · intro u v i j h
    exact panelRelation_adj M t h
  · intro v i j h
    exact panelRelation_left_bank M t ht h
  · exact panelRelation_covers_lower M t
  · intro u v i j r l h h'
    exact panelRelation_white_unique M t h h'
  · exact hij
  · exact hjn
  · exact hcap

/-- Every legal matching of the concrete split fan contains every right cap edge. -/
theorem split_matching_contains_right_caps (M : SplitMatchings (n := n) α) (t : Fin k)
    (ht : t.val + 1 = k) (i j : Nat) (hij : i < j) (hjn : j < n)
    (hcap : lastAlpha α ≤ i) : panelRelation M t i j i j := by
  apply all_right_caps_forced n (lastAlpha α) (panelRelation M t)
  · intro u v i j h
    exact panelRelation_adj M t h
  · intro u v i j h
    exact panelRelation_upper M t h
  · intro u i j h
    exact panelRelation_right_bank M t ht h
  · exact panelRelation_covers_lower M t
  · intro u v i j r l h h'
    exact panelRelation_white_unique M t h h'
  · exact hij
  · exact hjn
  · exact hcap


/-- Consecutive panel coordinates name the same seam parameter. -/
theorem alpha_across_seam (s t : Fin k) (h : t.val = s.val + 1) :
    rightAlpha α s = leftAlpha α t := by
  unfold rightAlpha leftAlpha
  congr 1
  apply Fin.ext
  exact h.symm

/-- Every rectangle vertex is covered by an ordinary edge, since both possible
seam connectors at its boundary were deleted in the split graph. -/
theorem panelRelation_covers_rectangle (M : SplitMatchings (n := n) α) (t : Fin k)
    (hsum : leftAlpha α t + rightAlpha α t ≤ n)
    (i j : Nat) (hij : i ≤ j) (hi : i < rightAlpha α t)
    (hδ : j - i < leftAlpha α t) : ∃ r l, panelRelation M t i j r l := by
  have hjn : j < n := by omega
  let b : Black k n := (t, ⟨i, by omega⟩, ⟨j, hjn⟩)
  have hb : splitBlack α b := by
    refine ⟨hij, ?_, ?_⟩
    · intro ht hz
      have he := leftAlpha_first α t ht
      change i = 0 at hz
      change j < firstAlpha α
      omega
    · intro ht heq
      have he := rightAlpha_last α t ht
      change i = j at heq
      change j < lastAlpha α
      omega
  let w := M.val ⟨b, hb⟩
  have hm : Matched M b w.val := ⟨hb, rfl⟩
  have he := matched_edge M hm
  have hw := matched_white_valid M hm
  rcases hwl : w.val with d | c
  · rw [hwl] at hm he
    exact ⟨d.2.1.val, d.2.2.val, b, d, hm, rfl, rfl, rfl,
      he.1.symm, rfl, rfl⟩
  · rw [hwl] at he hw
    rcases c with ⟨s, l⟩
    change ((t = s ∧ i = l.val ∧ j = l.val) ∨
      (t.val = s.val + 1 ∧ i = 0 ∧ j = l.val)) at he
    change s.val + 1 < k ∧ rightAlpha α s ≤ l.val at hw
    rcases he with ⟨ht, hil, hjl⟩ | ⟨ht, hiz, hjl⟩
    · subst s
      omega
    · have ha := alpha_across_seam (α := α) s t ht
      omega

/-- Every legal matching contains all red edges in each bottom rectangle. -/
theorem split_matching_contains_red_rectangles (M : SplitMatchings (n := n) α)
    (t : Fin k) (hsum : leftAlpha α t + rightAlpha α t ≤ n)
    (i j : Nat) (hij : i ≤ j) (hi : i < rightAlpha α t)
    (hδ : j - i < leftAlpha α t) : panelRelation M t i j i (j + 1) := by
  apply all_red_rectangles_forced (leftAlpha α t) (rightAlpha α t)
    (panelRelation M t)
  · intro i j r l h
    exact panelRelation_adj M t h
  · intro i j r l h
    exact panelRelation_lower M t h
  · exact panelRelation_covers_rectangle M t hsum
  · intro i j q v r l h h'
    exact panelRelation_black_unique M t h h'
  · exact hij
  · exact hi
  · exact hδ


/-- The prescribed pairing of removed vertices. This is an explicit relation,
not a certificate assumed about matchings. -/
def forcedPair (α : Fin (k + 1) → Nat) : Black k n → White k n → Prop
  | (t, i, j), .inl (s, r, l) => t = s ∧
      ((t.val = 0 ∧ firstAlpha α ≤ j.val - i.val ∧ r.val + 1 = i.val ∧ l = j) ∨
       (t.val + 1 = k ∧ lastAlpha α ≤ i.val ∧ r = i ∧ l = j) ∨
       (i.val < rightAlpha α t ∧ j.val - i.val < leftAlpha α t ∧
        r = i ∧ l.val = j.val + 1))
  | _, .inr _ => False

abbrev RemovedBlack (α : Fin (k + 1) → Nat) :=
  {b : Black k n // splitBlack α b ∧ ¬ peeledBlack α b}
abbrev RemovedWhite (α : Fin (k + 1) → Nat) :=
  {w : White k n // splitWhite α w ∧ ¬ peeledWhite α w}

theorem forcedPair_edge {b : Black k n} {w : White k n}
    (h : forcedPair α b w) : edge b w := by
  rcases b with ⟨t, i, j⟩
  cases w with
  | inr c => exact False.elim h
  | inl d =>
    rcases d with ⟨s, r, l⟩
    obtain ⟨ht, h⟩ := h
    refine ⟨ht, ?_⟩
    rcases h with ⟨_, _, hi, hj⟩ | ⟨_, _, hi, hj⟩ | ⟨_, _, hi, hj⟩
    · exact Or.inr (Or.inl ⟨hi, congrArg Fin.val hj⟩)
    · exact Or.inl ⟨congrArg Fin.val hi, congrArg Fin.val hj⟩
    · exact Or.inr (Or.inr ⟨congrArg Fin.val hi, hj⟩)

theorem removed_black_has_partner (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (b : RemovedBlack (n := n) α) :
    ∃ w : RemovedWhite (n := n) α, forcedPair α b.val w.val := by
  rcases b with ⟨⟨t, i, j⟩, hb, hn⟩
  have hij : i.val ≤ j.val := hb.1
  have hn' : ¬ (cappedBlack α (t, i, j) ∧ ¬ redBlack α (t, i, j)) := hn
  by_cases hL : t.val = 0 ∧ firstAlpha α ≤ j.val - i.val
  · have hip : 0 < i.val := by
      have hbank := hb.2.1 hL.1
      omega
    let r : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hrj : r.val < j.val := by dsimp [r]; omega
    have hdiff : firstAlpha α < j.val - r.val := by dsimp [r]; omega
    have hw : splitWhite α (.inl (t, r, j)) ∧
        ¬ peeledWhite α (.inl (t, r, j)) := by
      refine ⟨hrj, ?_⟩
      intro hw
      have := hw.1.2.1 hL.1
      omega
    refine ⟨⟨.inl (t, r, j), hw⟩, rfl, Or.inl ?_⟩
    exact ⟨hL.1, hL.2, by dsimp [r]; omega, rfl⟩
  · by_cases hR : t.val + 1 = k ∧ lastAlpha α ≤ i.val
    · have hij' : i.val < j.val := by
        have hbank := hb.2.2 hR.1
        omega
      have hw : splitWhite α (.inl (t, i, j)) ∧
          ¬ peeledWhite α (.inl (t, i, j)) := by
        refine ⟨hij', ?_⟩
        intro hw
        have := hw.1.2.2 hR.1
        omega
      exact ⟨⟨.inl (t, i, j), hw⟩, rfl, Or.inr (Or.inl ⟨hR.1, hR.2, rfl, rfl⟩)⟩
    · have hred : i.val < rightAlpha α t ∧ j.val - i.val < leftAlpha α t := by
        simp only [cappedBlack, redBlack] at hn'
        omega
      have hjn : j.val + 1 < n := by have := hsum t; omega
      let l : Fin n := ⟨j.val + 1, hjn⟩
      have hw : splitWhite α (.inl (t, i, l)) ∧
          ¬ peeledWhite α (.inl (t, i, l)) := by
        refine ⟨by change i.val < j.val + 1; omega, ?_⟩
        intro hw
        apply hw.2
        exact ⟨hred.1, by change j.val + 1 - i.val ≤ leftAlpha α t; omega⟩
      exact ⟨⟨.inl (t, i, l), hw⟩, rfl,
        Or.inr (Or.inr ⟨hred.1, hred.2, rfl, rfl⟩)⟩

theorem removed_white_has_partner (hk : 2 ≤ k)
    (w : RemovedWhite (n := n) α) :
    ∃ b : RemovedBlack (n := n) α, forcedPair α b.val w.val := by
  rcases w with ⟨w, hw, hn⟩
  cases w with
  | inr c => exact False.elim (hn ⟨hw, fun h => h⟩)
  | inl d =>
    rcases d with ⟨t, i, j⟩
    have hij : i.val < j.val := hw
    have hn' : ¬ (cappedWhite α (.inl (t, i, j)) ∧
      ¬ redWhite α (.inl (t, i, j))) := hn
    by_cases hL : t.val = 0 ∧ firstAlpha α < j.val - i.val
    · let u : Fin n := ⟨i.val + 1, by have := j.isLt; omega⟩
      have hlast : t.val + 1 ≠ k := by omega
      have hb : splitBlack α (t, u, j) ∧ ¬ peeledBlack α (t, u, j) := by
        refine ⟨⟨by change i.val + 1 ≤ j.val; omega, ?_, ?_⟩, ?_⟩
        · intro _ hz
          change i.val + 1 = 0 at hz
          omega
        · exact fun h => False.elim (hlast h)
        · intro hb
          have hδ := hb.1.2.1 hL.1
          change j.val - (i.val + 1) < firstAlpha α at hδ
          omega
      exact ⟨⟨(t, u, j), hb⟩, rfl,
        Or.inl ⟨hL.1, by change firstAlpha α ≤ j.val - (i.val + 1); omega, rfl, rfl⟩⟩
    · by_cases hR : t.val + 1 = k ∧ lastAlpha α ≤ i.val
      · have hfirst : t.val ≠ 0 := by omega
        have hb : splitBlack α (t, i, j) ∧ ¬ peeledBlack α (t, i, j) := by
          refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
          · exact fun h => False.elim (hfirst h)
          · intro _ he
            omega
          · intro hb
            have := hb.1.2.2 hR.1
            omega
        exact ⟨⟨(t, i, j), hb⟩, rfl, Or.inr (Or.inl ⟨hR.1, hR.2, rfl, rfl⟩)⟩
      · have hred : i.val < rightAlpha α t ∧ j.val - i.val ≤ leftAlpha α t := by
          simp only [cappedWhite, redWhite] at hn'
          omega
        let v : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
        have hiv : i.val ≤ v.val := by dsimp [v]; omega
        have hδ : v.val - i.val < leftAlpha α t := by dsimp [v]; omega
        have hb : splitBlack α (t, i, v) ∧ ¬ peeledBlack α (t, i, v) := by
          refine ⟨⟨hiv, ?_, ?_⟩, ?_⟩
          · intro ht hz
            have ha := leftAlpha_first α t ht
            change v.val < firstAlpha α
            omega
          · intro ht he
            have ha := rightAlpha_last α t ht
            change v.val < lastAlpha α
            omega
          · exact fun hb => hb.2 ⟨hred.1, hδ⟩
        exact ⟨⟨(t, i, v), hb⟩, rfl,
          Or.inr (Or.inr ⟨hred.1, hδ, rfl, by dsimp [v]; omega⟩)⟩


/-- The explicit prescription has at most one white partner. -/
theorem forcedPair_unique_white (hk : 2 ≤ k) {b : Black k n} {w w' : White k n}
    (h : forcedPair α b w) (h' : forcedPair α b w') : w = w' := by
  rcases b with ⟨t, i, j⟩
  cases w with
  | inr c => exact False.elim h
  | inl d =>
    cases w' with
    | inr c => exact False.elim h'
    | inl d' =>
      rcases d with ⟨s, r, l⟩
      rcases d' with ⟨s', r', l'⟩
      obtain ⟨ht, h⟩ := h
      obtain ⟨ht', h'⟩ := h'
      subst s
      subst s'
      have ha := leftAlpha_first α t
      have hz := rightAlpha_last α t
      apply congrArg Sum.inl
      apply black_label_ext (t, r, l) (t, r', l') rfl
      · change r.val = r'.val
        rcases h with ⟨_, _, hi, _⟩ | ⟨_, _, hi, _⟩ | ⟨_, _, hi, _⟩ <;>
          rcases h' with ⟨_, _, hi', _⟩ | ⟨_, _, hi', _⟩ | ⟨_, _, hi', _⟩ <;> omega
      · change l.val = l'.val
        rcases h with ⟨_, _, _, hj⟩ | ⟨_, _, _, hj⟩ | ⟨_, _, _, hj⟩ <;>
          rcases h' with ⟨_, _, _, hj'⟩ | ⟨_, _, _, hj'⟩ | ⟨_, _, _, hj'⟩ <;> omega

/-- The prescription has at most one black partner among valid upper cells. -/
theorem forcedPair_unique_black (hk : 2 ≤ k) {b b' : Black k n} {w : White k n}
    (hb : splitBlack α b) (hb' : splitBlack α b')
    (h : forcedPair α b w) (h' : forcedPair α b' w) : b = b' := by
  rcases b with ⟨t, i, j⟩
  rcases b' with ⟨t', i', j'⟩
  cases w with
  | inr c => exact False.elim h
  | inl d =>
    rcases d with ⟨s, r, l⟩
    obtain ⟨ht, h⟩ := h
    obtain ⟨ht', h'⟩ := h'
    subst t
    subst t'
    have ha := leftAlpha_first α s
    have hz := rightAlpha_last α s
    have hij : i.val ≤ j.val := hb.1
    have hij' : i'.val ≤ j'.val := hb'.1
    apply black_label_ext (s, i, j) (s, i', j') rfl
    · change i.val = i'.val
      rcases h with ⟨_, _, hi, hj⟩ | ⟨_, _, hi, hj⟩ | ⟨_, _, hi, hj⟩ <;>
        rcases h' with ⟨_, _, hi', hj'⟩ | ⟨_, _, hi', hj'⟩ | ⟨_, _, hi', hj'⟩ <;> omega
    · change j.val = j'.val
      rcases h with ⟨_, _, hi, hj⟩ | ⟨_, _, hi, hj⟩ | ⟨_, _, hi, hj⟩ <;>
        rcases h' with ⟨_, _, hi', hj'⟩ | ⟨_, _, hi', hj'⟩ | ⟨_, _, hi', hj'⟩ <;> omega

/-- A completely explicit forced matching of the deleted cells. Existence and
uniqueness were proved from the coordinate formulas above. -/
noncomputable def removedEquiv (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n) :
    RemovedBlack (n := n) α ≃ RemovedWhite (n := n) α := by
  let f : RemovedBlack (n := n) α → RemovedWhite (n := n) α :=
    fun b => Classical.choose (removed_black_has_partner hk hsum b)
  have hf (b) : forcedPair α b.val (f b).val :=
    Classical.choose_spec (removed_black_has_partner hk hsum b)
  apply Equiv.ofBijective f
  constructor
  · intro b b' he
    apply Subtype.ext
    apply forcedPair_unique_black hk b.property.1 b'.property.1 (hf b)
    simpa only [he] using hf b'
  · intro w
    obtain ⟨b, hb⟩ := removed_white_has_partner hk w
    exact ⟨b, Subtype.ext (forcedPair_unique_white hk (hf b) hb)⟩

theorem removedEquiv_pair (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (b : RemovedBlack (n := n) α) :
    forcedPair α b.val ((removedEquiv hk hsum) b).val := by
  exact Classical.choose_spec (removed_black_has_partner hk hsum b)


theorem panelRelation_to_matched (M : SplitMatchings (n := n) α)
    (b d : Black k n) (ht : d.1 = b.1)
    (h : panelRelation M b.1 b.2.1.val b.2.2.val d.2.1.val d.2.2.val) :
    Matched M b (.inl d) := by
  obtain ⟨b', d', hm, hbt, hbi, hbj, hdt, hdi, hdj⟩ := h
  have hb : b' = b := black_label_ext _ _ hbt hbi hbj
  have hd : d' = d := black_label_ext _ _ (hdt.trans ht.symm) hdi hdj
  simpa only [hb, hd] using hm

/-- The explicit deleted-cell pairing occurs in every legal split matching. -/
theorem forcedPair_matched (M : SplitMatchings (n := n) α)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (b : RemovedBlack (n := n) α) (w : RemovedWhite (n := n) α)
    (h : forcedPair α b.val w.val) : Matched M b.val w.val := by
  rcases b with ⟨⟨t, i, j⟩, hb⟩
  rcases w with ⟨w, hw⟩
  cases w with
  | inr c => exact False.elim h
  | inl d =>
    rcases d with ⟨s, r, l⟩
    obtain ⟨ht, h⟩ := h
    subst s
    apply panelRelation_to_matched M (t, i, j) (t, r, l) rfl
    change panelRelation M t i.val j.val r.val l.val
    have hij : i.val ≤ j.val := hb.1.1
    have hrl : r.val < l.val := hw.1
    rcases h with ⟨h0, hcap, hi, hj⟩ | ⟨hlast, hcap, hi, hj⟩ |
      ⟨hu, hδ, hi, hj⟩
    · have hcap' : firstAlpha α < l.val - r.val := by omega
      have hp := split_matching_contains_left_caps M t h0 r.val l.val hrl l.isLt hcap'
      simpa only [hi, hj] using hp
    · have hp := split_matching_contains_right_caps M t hlast r.val l.val hrl l.isLt
        (by simpa only [hi] using hcap)
      simpa only [hi, hj] using hp
    · have hp := split_matching_contains_red_rectangles M t (hsum t)
        i.val j.val hij hu hδ
      simpa only [hi, hj] using hp

theorem peeledBlack_split {b : Black k n} (h : peeledBlack α b) : splitBlack α b := by
  rcases b with ⟨t, i, j⟩
  obtain ⟨hb, _⟩ := h
  refine ⟨hb.1, ?_, ?_⟩
  · intro ht hi
    have := hb.2.1 ht
    omega
  · intro ht hij
    have := hb.2.2 ht
    omega

theorem peeledWhite_split {w : White k n} (h : peeledWhite α w) : splitWhite α w := by
  cases w with
  | inl d => exact h.1.1
  | inr c => exact h.1

/-- A split matching preserves the kept/deleted partition. This follows from
forcedness and injectivity, rather than being part of the matching data. -/
theorem matching_preserves_peeled (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (M : SplitMatchings (n := n) α) (b : {b // splitBlack α b}) :
    peeledBlack α b.val ↔ peeledWhite α (M.val b).val := by
  have hm : Matched M b.val (M.val b).val := ⟨b.property, rfl⟩
  constructor
  · intro hb
    by_contra hw
    let w : RemovedWhite (n := n) α := ⟨(M.val b).val, (M.val b).property, hw⟩
    let d := (removedEquiv hk hsum).symm w
    have he : forcedPair α d.val w.val := by
      have := removedEquiv_pair hk hsum d
      simpa only [d, Equiv.apply_symm_apply] using this
    have hd := forcedPair_matched M hsum d w he
    have hh : b.val = d.val := matched_unique_black M hm hd
    exact d.property.2 (hh ▸ hb)
  · intro hw
    by_contra hb
    let d : RemovedBlack (n := n) α := ⟨b.val, b.property, hb⟩
    let w := (removedEquiv hk hsum) d
    have hd := forcedPair_matched M hsum d w (removedEquiv_pair hk hsum d)
    have hh : (M.val b).val = w.val := matched_unique_white M hm hd
    exact w.property.2 (hh ▸ hw)

abbrev PeeledMatchings (α : Fin (k + 1) → Nat) :=
  Matchings (@edge k n) (peeledBlack α) (peeledWhite α)

/-- Restrict a matching after all forced caps and rectangles have been removed. -/
noncomputable def restrictPeeling (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (M : SplitMatchings (n := n) α) : PeeledMatchings (n := n) α := by
  let f : {b // peeledBlack α b} → {w // peeledWhite α w} := fun b =>
    ⟨(M.val ⟨b.val, peeledBlack_split b.property⟩).val,
      (matching_preserves_peeled hk hsum M _).mp b.property⟩
  let g : {w // peeledWhite α w} → {b // peeledBlack α b} := fun w =>
    ⟨(M.val.symm ⟨w.val, peeledWhite_split w.property⟩).val,
      (matching_preserves_peeled hk hsum M _).mpr (by
        simpa only [Equiv.apply_symm_apply] using w.property)⟩
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro b
    apply Subtype.ext
    change (M.val.symm (M.val ⟨b.val, peeledBlack_split b.property⟩)).val = b.val
    exact congrArg Subtype.val (M.val.symm_apply_apply ⟨b.val, peeledBlack_split b.property⟩)
  · intro w
    apply Subtype.ext
    change (M.val (M.val.symm ⟨w.val, peeledWhite_split w.property⟩)).val = w.val
    exact congrArg Subtype.val (M.val.apply_symm_apply ⟨w.val, peeledWhite_split w.property⟩)
  · intro b
    exact M.property ⟨b.val, peeledBlack_split b.property⟩


/-- Partition an active vertex type into retained and removed vertices. -/
noncomputable def partitionEquiv {A : Type*} (P Q : A → Prop)
    (h : ∀ {a}, Q a → P a) : {a // P a} ≃ {a // Q a} ⊕ {a // P a ∧ ¬ Q a} := by
  classical
  exact {
    toFun := fun a => if hq : Q a.val then .inl ⟨a.val, hq⟩
      else .inr ⟨a.val, a.property, hq⟩
    invFun := fun x => match x with
      | .inl a => ⟨a.val, h a.property⟩
      | .inr a => ⟨a.val, a.property.1⟩
    left_inv := by
      intro a
      by_cases hq : Q a.val
      · simp only [dif_pos hq]
      · simp only [dif_neg hq]
    right_inv := by
      intro x
      cases x with
      | inl a => simp only [dif_pos a.property]
      | inr a => simp only [dif_neg a.property.2]
  }

@[simp] theorem partitionEquiv_pos {A : Type*} (P Q : A → Prop)
    (h : ∀ {a}, Q a → P a) (a : {a // P a}) (hq : Q a.val) :
    partitionEquiv P Q h a = .inl ⟨a.val, hq⟩ := by
  classical
  simp only [partitionEquiv, Equiv.coe_fn_mk, dif_pos hq]

@[simp] theorem partitionEquiv_neg {A : Type*} (P Q : A → Prop)
    (h : ∀ {a}, Q a → P a) (a : {a // P a}) (hq : ¬ Q a.val) :
    partitionEquiv P Q h a = .inr ⟨a.val, a.property, hq⟩ := by
  classical
  simp only [partitionEquiv, Equiv.coe_fn_mk, dif_neg hq]

/-- Restore all forced cells to a retained matching in one finite operation. -/
noncomputable def restorePeeling (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (N : PeeledMatchings (n := n) α) : SplitMatchings (n := n) α := by
  let eB := partitionEquiv (A := Black k n) (splitBlack α) (peeledBlack α) peeledBlack_split
  let eW := partitionEquiv (A := White k n) (splitWhite α) (peeledWhite α) peeledWhite_split
  let e := eB.trans ((Equiv.sumCongr N.val (removedEquiv hk hsum)).trans eW.symm)
  refine ⟨e, ?_⟩
  intro b
  classical
  by_cases hb : peeledBlack α b.val
  · have he : (e b).val = (N.val ⟨b.val, hb⟩).val := by
      simp only [e, eB, Equiv.trans_apply, partitionEquiv_pos _ _ _ b hb,
        Equiv.sumCongr_apply, Sum.map_inl]
      rfl
    rw [he]
    exact N.property ⟨b.val, hb⟩
  · have he : (e b).val = ((removedEquiv hk hsum) ⟨b.val, b.property, hb⟩).val := by
      simp only [e, eB, Equiv.trans_apply, partitionEquiv_neg _ _ _ b hb,
        Equiv.sumCongr_apply, Sum.map_inr]
      rfl
    rw [he]
    exact forcedPair_edge (removedEquiv_pair hk hsum ⟨b.val, b.property, hb⟩)

@[simp] theorem restorePeeling_kept (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (N : PeeledMatchings (n := n) α) (b : {b // splitBlack α b})
    (hb : peeledBlack α b.val) :
    ((restorePeeling hk hsum N).val b).val = (N.val ⟨b.val, hb⟩).val := by
  classical
  simp only [restorePeeling, Equiv.trans_apply, partitionEquiv_pos _ _ _ b hb,
    Equiv.sumCongr_apply, Sum.map_inl]
  rfl

@[simp] theorem restorePeeling_removed (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (N : PeeledMatchings (n := n) α) (b : {b // splitBlack α b})
    (hb : ¬ peeledBlack α b.val) :
    ((restorePeeling hk hsum N).val b).val =
      ((removedEquiv hk hsum) ⟨b.val, b.property, hb⟩).val := by
  classical
  simp only [restorePeeling, Equiv.trans_apply, partitionEquiv_neg _ _ _ b hb,
    Equiv.sumCongr_apply, Sum.map_inr]
  rfl

@[simp] theorem restrictPeeling_apply (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (M : SplitMatchings (n := n) α) (b : {b // peeledBlack α b}) :
    ((restrictPeeling hk hsum M).val b).val =
      (M.val ⟨b.val, peeledBlack_split b.property⟩).val := rfl

/-- Complete forced-peeling bijection for the concrete split fan graph. -/
noncomputable def peelingEquiv (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n) :
    SplitMatchings (n := n) α ≃ PeeledMatchings (n := n) α := by
  refine ⟨restrictPeeling hk hsum, restorePeeling hk hsum, ?_, ?_⟩
  · intro M
    apply Subtype.ext
    apply Equiv.ext
    intro b
    apply Subtype.ext
    classical
    by_cases hb : peeledBlack α b.val
    · rw [restorePeeling_kept hk hsum _ b hb]
      rfl
    · rw [restorePeeling_removed hk hsum _ b hb]
      let d : RemovedBlack (n := n) α := ⟨b.val, b.property, hb⟩
      let w := (removedEquiv hk hsum) d
      have hm := forcedPair_matched M hsum d w (removedEquiv_pair hk hsum d)
      exact (matched_unique_white M ⟨b.property, rfl⟩ hm).symm
  · intro N
    apply Subtype.ext
    apply Equiv.ext
    intro b
    apply Subtype.ext
    rw [restrictPeeling_apply]
    exact restorePeeling_kept hk hsum N _ b.property


/-- Transport from the removal masks to the cell table of the theorem. -/
noncomputable def peeledRetainedEquiv (hk : 2 ≤ k) :
    PeeledMatchings (n := n) α ≃ RetainedMatchings (n := n) α := by
  let eB := Equiv.subtypeEquivRight (peeledBlack_iff_retained (n := n) hk α)
  let eW := Equiv.subtypeEquivRight (peeledWhite_iff_retained (n := n) hk α)
  let f : PeeledMatchings (n := n) α → RetainedMatchings (n := n) α :=
    fun M => ⟨eB.symm.trans (M.val.trans eW), fun b => M.property (eB.symm b)⟩
  let g : RetainedMatchings (n := n) α → PeeledMatchings (n := n) α :=
    fun M => ⟨eB.trans (M.val.trans eW.symm), fun b => M.property (eB b)⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro M
    apply Subtype.ext
    apply Equiv.ext
    intro b
    apply Subtype.ext
    rfl
  · intro M
    apply Subtype.ext
    apply Equiv.ext
    intro b
    apply Subtype.ext
    rfl

/-- The graph-to-kinked-domain matching bijection, with the masks exactly as in
Section 5 of the manuscript. -/
noncomputable def splitRetainedEquiv (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n) :
    SplitMatchings (n := n) α ≃ RetainedMatchings (n := n) α :=
  (peelingEquiv hk hsum).trans (peeledRetainedEquiv hk)

open scoped BigOperators

@[to_additive partition_sum]
theorem partition_product {A R : Type*} [Fintype A] [CommMonoid R]
    (P Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ {a}, Q a → P a)
    (f : {a // P a} → R) :
    (∏ a, f a) = (∏ a : {a // Q a}, f ⟨a.val, h a.property⟩) *
      ∏ a : {a // P a ∧ ¬ Q a}, f ⟨a.val, a.property.1⟩ := by
  classical
  have he := (partitionEquiv P Q h).symm.prod_comp f
  rw [Fintype.prod_sum_type] at he
  exact he.symm

/-- Weight of an actual matching; no precomputed matching weight is assumed. -/
@[to_additive matchingScore]
noncomputable def matchingWeight {B W R : Type*} [Fintype B] [CommMonoid R]
    {E : B → W → Prop} {PB : B → Prop} {PW : W → Prop}
    (weight : B → W → R) (M : Matchings E PB PW) : R := by
  classical
  exact ∏ b : {b // PB b}, weight b.val (M.val b).val

/-- Weight of the concrete forced cap and rectangle edges. -/
@[to_additive forcedScore]
noncomputable def forcedWeight {R : Type*} [CommMonoid R] (hk : 2 ≤ k)
    (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (weight : Black k n → White k n → R) : R := by
  classical
  exact ∏ b : RemovedBlack (n := n) α, weight b.val ((removedEquiv hk hsum) b).val

/-- Removing the forced cells factors every matching weight by the same
explicit product. This is proved for arbitrary commutative-monoid weights. -/
@[to_additive matchingScore_peeling]
theorem matchingWeight_peeling {R : Type*} [CommMonoid R]
    (hk : 2 ≤ k) (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (weight : Black k n → White k n → R) (M : SplitMatchings (n := n) α) :
    matchingWeight weight M = matchingWeight weight (restrictPeeling hk hsum M) *
      forcedWeight hk hsum weight := by
  classical
  unfold matchingWeight forcedWeight
  rw [partition_product (splitBlack α) (peeledBlack α) peeledBlack_split]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  congr 1
  let w := (removedEquiv hk hsum) b
  have hm := forcedPair_matched M hsum b w (removedEquiv_pair hk hsum b)
  exact matched_unique_white M ⟨b.property.1, rfl⟩ hm


noncomputable instance matchingsFintype {B W : Type*} [Fintype B] [Fintype W]
    (E : B → W → Prop) (PB : B → Prop) (PW : W → Prop) :
    Fintype (Matchings E PB PW) := by
  classical
  unfold Matchings
  infer_instance

/-- The finite dimer partition function of an explicitly masked graph. -/
noncomputable def partitionFunction {B W R : Type*} [Fintype B] [Fintype W]
    [CommSemiring R] (E : B → W → Prop) (PB : B → Prop) (PW : W → Prop)
    (weight : B → W → R) : R := by
  classical
  exact ∑ M : Matchings E PB PW, matchingWeight weight M

/-- The partition function factors by the product of forced edge weights. -/
theorem partitionFunction_peeling {R : Type*} [CommSemiring R]
    (hk : 2 ≤ k) (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (weight : Black k n → White k n → R) :
    partitionFunction edge (splitBlack α) (splitWhite α) weight =
      partitionFunction edge (peeledBlack α) (peeledWhite α) weight *
      forcedWeight hk hsum weight := by
  classical
  unfold partitionFunction
  let e := peelingEquiv hk hsum
  calc
    _ = ∑ N : PeeledMatchings (n := n) α, matchingWeight weight (e.symm N) :=
      (e.symm.sum_comp (matchingWeight weight)).symm
    _ = ∑ N : PeeledMatchings (n := n) α,
        matchingWeight weight N * forcedWeight hk hsum weight := by
      apply Finset.sum_congr rfl
      intro N hN
      have h := matchingWeight_peeling hk hsum weight (e.symm N)
      have he : restrictPeeling hk hsum (e.symm N) = N := e.apply_symm_apply N
      simpa only [he] using h
    _ = _ := (Finset.sum_mul Finset.univ
      (fun N : PeeledMatchings (n := n) α => matchingWeight weight N)
      (forcedWeight hk hsum weight)).symm

@[to_additive matchingScore_retained]
theorem matchingWeight_retained {R : Type*} [CommMonoid R]
    (hk : 2 ≤ k) (weight : Black k n → White k n → R)
    (M : PeeledMatchings (n := n) α) :
    matchingWeight weight ((peeledRetainedEquiv hk) M) = matchingWeight weight M := by
  classical
  let eB := Equiv.subtypeEquivRight (peeledBlack_iff_retained (n := n) hk α)
  exact (eB.prod_comp (fun b => weight b.val (((peeledRetainedEquiv hk) M).val b).val)).symm

/-- The same factorization with the paper's explicit retained-cell masks. -/
theorem partitionFunction_retained {R : Type*} [CommSemiring R]
    (hk : 2 ≤ k) (hsum : ∀ t, leftAlpha α t + rightAlpha α t ≤ n)
    (weight : Black k n → White k n → R) :
    partitionFunction edge (splitBlack α) (splitWhite α) weight =
      partitionFunction edge (retainedBlack α) (retainedWhite α) weight *
      forcedWeight hk hsum weight := by
  rw [partitionFunction_peeling hk hsum]
  congr 1
  classical
  unfold partitionFunction
  let e := peeledRetainedEquiv (n := n) (α := α) hk
  calc
    _ = ∑ M : PeeledMatchings (n := n) α, matchingWeight weight (e M) := by
      apply Finset.sum_congr rfl
      intro M hM
      exact (matchingWeight_retained hk weight M).symm
    _ = _ := e.sum_comp (matchingWeight weight)

end ConcreteRelations

end FanIdentity.Full
