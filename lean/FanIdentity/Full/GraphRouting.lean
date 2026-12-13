import FanIdentity.Full.MatchingPaths
import FanIdentity.Full.SweepInverse
import FanIdentity.Full.TriangularPaths
import FanIdentity.Full.ActualPanelOrder

/-! Concrete panel paths extracted from actual contracted matching arrows. -/
noncomputable section
namespace FanIdentity.Full.GraphRouting
open SweepPaths
attribute [local instance] Classical.propDecidable
variable {k n : Nat} {α : Fin (k+1) → Nat}

abbrev Domain (α : Fin (k+1) → Nat) (v : Fin (k*(n*n))) :=
  referenceActive α (topologicalEquiv.symm v)
abbrev Codomain (α : Fin (k+1) → Nat) (v : Fin (k*(n*n))) :=
  splitBlack α (topologicalEquiv.symm v)
abbrev Source (α : Fin (k+1) → Nat) := Sources (Domain (n:=n) α) (Codomain α)

def history (M : SplitMatchings (n:=n) α) : History (Domain (n:=n) α) (Codomain α) :=
  historyOfFlow (orderedSuccessor M) (orderedSuccessor_increases M)

def state (M : SplitMatchings (n:=n) α) (r : Nat) (s : Source (n:=n) α) : Black k n :=
  topologicalEquiv.symm ((history M).state r s)

def Visits (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) (b : Black k n) : Prop :=
  (history M).state (topologicalIndex b).val s = topologicalIndex b

def next (M : SplitMatchings (n:=n) α) (b : Black k n) : Black k n :=
  if hb : referenceActive α b then (contractedSuccessor M ⟨b,hb⟩).val else b

def iterate (M : SplitMatchings (n:=n) α) : Nat → Black k n → Black k n
  | 0,b => b
  | r+1,b => next M (iterate M r b)

@[simp] theorem state_zero (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    state M 0 s = topologicalEquiv.symm s.val := rfl

@[simp] theorem next_of_domain (M : SplitMatchings (n:=n) α) (b : Black k n)
    (hb : referenceActive α b) : next M b = (contractedSuccessor M ⟨b,hb⟩).val := by
  simp only [next,dif_pos hb]

theorem orderedSuccessor_physical (M : SplitMatchings (n:=n) α)
    (v : {v // Domain (n:=n) α v}) :
    topologicalEquiv.symm (orderedSuccessor M v).val =
      (contractedSuccessor M ((orderedMaskEquiv (referenceActive α)).symm v)).val := by
  change topologicalEquiv.symm
    (topologicalEquiv (contractedSuccessor M ((orderedMaskEquiv (referenceActive α)).symm v)).val) = _
  exact topologicalEquiv.symm_apply_apply _

theorem state_step (M : SplitMatchings (n:=n) α) (r : Nat) (s : Source (n:=n) α) :
    state M (r+1) s = state M r s ∨ networkStep (state M r s) (state M (r+1) s) := by
  unfold state history
  change topologicalEquiv.symm (sweep _ _ (orderedSuccessor M) (r+1) s) =
    topologicalEquiv.symm (sweep _ _ (orderedSuccessor M) r s) ∨
    networkStep (topologicalEquiv.symm (sweep _ _ (orderedSuccessor M) r s))
      (topologicalEquiv.symm (sweep _ _ (orderedSuccessor M) (r+1) s))
  simp only [sweep]
  split_ifs with hr
  · unfold advance
    split_ifs with hd
    · have h := contractedSuccessor_step M
        ((orderedMaskEquiv (referenceActive α)).symm ⟨sweep _ _ (orderedSuccessor M) r s,hd⟩)
      rw [orderedSuccessor_physical]
      exact h
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem visits_advance (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hd : referenceActive α b) :
    (history M).state ((topologicalIndex b).val+1) s = topologicalIndex (next M b) := by
  change sweep _ _ (orderedSuccessor M) ((topologicalIndex b).val+1) s = _
  simp only [sweep]
  change (if ((history M).state (topologicalIndex b).val s).val = (topologicalIndex b).val
    then advance _ _ (orderedSuccessor M) ((history M).state (topologicalIndex b).val s)
    else (history M).state (topologicalIndex b).val s) = _
  rw [hv,if_pos rfl]
  have hd' : Domain α (topologicalIndex b) := by
    change referenceActive α (topologicalEquiv.symm (topologicalEquiv b))
    simpa only [Equiv.symm_apply_apply] using hd
  rw [advance,dif_pos hd',next_of_domain M b hd]
  apply topologicalEquiv.symm.injective
  rw [orderedSuccessor_physical]
  change (contractedSuccessor M ((orderedMaskEquiv (referenceActive α)).symm
    ((orderedMaskEquiv (referenceActive α)) ⟨b,hd⟩))).val =
      topologicalEquiv.symm (topologicalEquiv (contractedSuccessor M ⟨b,hd⟩).val)
  simp only [Equiv.symm_apply_apply]

theorem visits_nonfixed (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hd : referenceActive α b) : next M b ≠ b := by
  have hd' : Domain α (topologicalIndex b) := by
    change referenceActive α (topologicalEquiv.symm (topologicalEquiv b))
    simpa only [Equiv.symm_apply_apply] using hd
  have hm := (history M).occupied_domain_moves hd' s hv
  rw [visits_advance M s b hv hd] at hm
  exact fun he => hm (congrArg topologicalIndex he)

theorem visits_step (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hd : referenceActive α b) :
    networkStep b (next M b) := by
  have hs := contractedSuccessor_step M ⟨b,hd⟩
  rw [←next_of_domain M b hd] at hs
  exact hs.resolve_left (visits_nonfixed M s b hv hd)

theorem visits_next (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hd : referenceActive α b) : Visits M s (next M b) := by
  have he := visits_advance M s b hv hd
  have hi := networkStep_increases (visits_step M s b hv hd)
  have hw := (history M).waits_until s ((topologicalIndex b).val+1)
    (topologicalIndex (next M b)).val (by omega) (by rw [he])
  exact hw.trans he

theorem visits_unique (M : SplitMatchings (n:=n) α) {s q : Source (n:=n) α}
    {b : Black k n} (hs : Visits M s b) (hq : Visits M q b) : s=q :=
  (history M).distinct _ (hs.trans hq.symm)

theorem source_visits (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    Visits M s (topologicalEquiv.symm s.val) := by
  have ht : topologicalIndex (topologicalEquiv.symm s.val) = s.val :=
    topologicalEquiv.apply_symm_apply s.val
  simp only [Visits,ht]
  exact (history M).source_waits s

/-- Away from the diagonal, every actual departure stays in the same panel
and decreases the reverse-time difference by exactly one. -/
theorem ordinary_step_data {b c : Black k n} (hb : b.2.1.val < b.2.2.val)
    (hc : c.2.1.val ≤ c.2.2.val) (he : networkStep b c) :
    c.1=b.1 ∧ c.2.2.val-c.2.1.val+1=b.2.2.val-b.2.1.val ∧
    b.2.1.val ≤ c.2.1.val ∧ c.2.1.val ≤ b.2.1.val+1 := by
  rcases b with ⟨t,i,j⟩
  rcases c with ⟨u,r,l⟩
  rcases he with ⟨ht,⟨hi,hj⟩|⟨hi,hj⟩⟩ | ⟨_,hij,_,_⟩
  · subst u
    subst l
    simp only at hb hc ⊢
    exact ⟨True.intro,by omega,by omega,by omega⟩
  · subst u
    subst r
    simp only at hb hc ⊢
    exact ⟨True.intro,by omega,by omega,by omega⟩
  · have := congrArg Fin.val hij
    simp only at hb
    omega

theorem next_valid (M : SplitMatchings (n:=n) α) (b : Black k n)
    (hd : referenceActive α b) : (next M b).2.1.val ≤ (next M b).2.2.val := by
  rw [next_of_domain M b hd]
  exact (contractedSuccessor M ⟨b,hd⟩).property.1

/-- Iterating from an actually occupied left-boundary port traces exactly
one triangular panel, with no skipped reverse-time layers. -/
theorem iterate_panel (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hi : b.2.1.val=0)
    (r : Nat) (hr : r ≤ b.2.2.val) :
    Visits M s (iterate M r b) ∧ (iterate M r b).1=b.1 ∧
    (iterate M r b).2.2.val-(iterate M r b).2.1.val=b.2.2.val-r ∧
    (iterate M r b).2.1.val ≤ (iterate M r b).2.2.val ∧
    (iterate M r b).2.1.val ≤ r := by
  induction r with
  | zero =>
    simp only [iterate,Nat.sub_zero]
    exact ⟨hv,True.intro,by omega,by omega,by omega⟩
  | succ r ih =>
    obtain ⟨hvis,ht,hdiff,hvalid,hibound⟩ := ih (by omega)
    have hoff : (iterate M r b).2.1.val < (iterate M r b).2.2.val := by omega
    have hdom : referenceActive α (iterate M r b) := Or.inl hoff
    have hs := ordinary_step_data hoff (next_valid M _ hdom) (visits_step M s _ hvis hdom)
    simp only [iterate]
    exact ⟨visits_next M s _ hvis hdom,hs.1.trans ht,by omega,
      next_valid M _ hdom,by omega⟩

/-- The actual triangular path within one panel, obtained from the original
matching by reversing the exactly J successor steps. -/
def panelPath (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hi : b.2.1.val=0) : TriangularPaths.Path b.2.2.val where
  height q := if q ≤ b.2.2.val then (iterate M (b.2.2.val-q) b).2.1.val else 0
  zero_beyond := by
    intro q hq
    by_cases hq' : q ≤ b.2.2.val
    · have he : b.2.2.val-q=0 := by omega
      simp only [if_pos hq',he,iterate,hi]
    · simp only [if_neg hq']
  step := by
    intro q
    by_cases hq : q < b.2.2.val
    · have hq0 : q ≤ b.2.2.val := by omega
      have hq1 : q+1 ≤ b.2.2.val := by omega
      simp only [if_pos hq0,if_pos hq1]
      let r := b.2.2.val-(q+1)
      obtain ⟨hvis,_,hdiff,hvalid,_⟩ := iterate_panel M s b hv hi r (by dsimp [r];omega)
      have hoff : (iterate M r b).2.1.val < (iterate M r b).2.2.val := by
        have hrq : r < b.2.2.val := by dsimp [r];omega
        omega
      have hdom : referenceActive α (iterate M r b) := Or.inl hoff
      have hs := ordinary_step_data hoff (next_valid M _ hdom) (visits_step M s _ hvis hdom)
      have he : b.2.2.val-q=r+1 := by dsimp [r];omega
      rw [he]
      exact ⟨hs.2.2.1,hs.2.2.2⟩
    · have hq1 : ¬q+1 ≤ b.2.2.val := by omega
      simp only [if_neg hq1]
      by_cases he : q ≤ b.2.2.val
      · have hz : b.2.2.val-q=0 := by omega
        simp only [if_pos he,hz,iterate,hi,le_refl,zero_le,zero_add,and_self]
      · simp only [if_neg he,le_refl,zero_le,zero_add,and_self]


/-- Every vertex of the extracted path is an actual visited graph vertex. -/
theorem panelPath_vertex (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hi : b.2.1.val=0)
    (q : Nat) (hq : q ≤ b.2.2.val) :
    let v := iterate M (b.2.2.val-q) b
    Visits M s v ∧ v.1=b.1 ∧
    v.2.1.val=(panelPath M s b hv hi).height q ∧
    v.2.2.val=(panelPath M s b hv hi).height q+q := by
  obtain ⟨hvis,ht,hdiff,hvalid,_⟩ := iterate_panel M s b hv hi (b.2.2.val-q) (by omega)
  simp only [panelPath,if_pos hq]
  exact ⟨hvis,ht,True.intro,by omega⟩

/-- Distinct source particles give vertex-disjoint paths in any panel they
both traverse. Disjointness is proved from the actual matching sweep. -/
theorem panelPath_disjoint (M : SplitMatchings (n:=n) α)
    {s q : Source (n:=n) α} (hsq : s≠q) (b c : Black k n)
    (hb : Visits M s b) (hc : Visits M q c)
    (hib : b.2.1.val=0) (hic : c.2.1.val=0) (ht : b.1=c.1) :
    (panelPath M s b hb hib).Disjoint (panelPath M q c hc hic) := by
  intro r hrb hrc he
  obtain ⟨hvb,htb,hib',hjb⟩ := panelPath_vertex M s b hb hib r hrb
  obtain ⟨hvc,htc,hic',hjc⟩ := panelPath_vertex M q c hc hic r hrc
  have hv : iterate M (b.2.2.val-r) b=iterate M (c.2.2.val-r) c :=
    black_label_ext _ _ (htb.trans (ht.trans htc.symm))
      (hib'.trans (he.trans hic'.symm)) (by omega)
  rw [hv] at hvb
  exact hsq (visits_unique M hvb hvc)

def exitVertex (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) : Black k n :=
  state M (k*(n*n)) s

def exitStage (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) : Fin k :=
  (exitVertex M s).1

theorem state_panel_step (M : SplitMatchings (n:=n) α) (r : Nat) (s : Source (n:=n) α) :
    (state M r s).1.val ≤ (state M (r+1) s).1.val := by
  rcases state_step M r s with he | he
  · rw [he]
  · change ((state M r s).1=(state M (r+1) s).1 ∧ _) ∨
      ((state M (r+1) s).1.val=(state M r s).1.val+1 ∧ _) at he
    rcases he with ⟨he,_⟩ | ⟨he,_⟩
    · exact Nat.le_of_eq (congrArg Fin.val he)
    · omega

theorem state_panel_mono (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    Monotone (fun r => (state M r s).1.val) := by
  intro r u hru
  induction u,hru using Nat.le_induction with
  | base => rfl
  | succ u hru ih => exact ih.trans (state_panel_step M u s)

theorem visits_stage_le_exit (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) : b.1.val ≤ (exitStage M s).val := by
  have hh := state_panel_mono M s (Nat.le_of_lt (topologicalIndex b).isLt)
  have hs : state M (topologicalIndex b).val s=b := by
    unfold state
    rw [hv]
    exact topologicalEquiv.symm_apply_apply b
  change (state M (topologicalIndex b).val s).1.val ≤ (exitStage M s).val at hh
  rwa [hs] at hh

/-- Once a visited vertex has no successor, it is the actual final sink. -/
theorem visits_not_domain_exit (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hd : ¬referenceActive α b) : exitVertex M s=b := by
  have hd' : ¬Domain α (topologicalIndex b) := by
    change ¬referenceActive α (topologicalEquiv.symm (topologicalEquiv b))
    simpa only [Equiv.symm_apply_apply] using hd
  have hs : (history M).state ((topologicalIndex b).val+1) s = topologicalIndex b := by
    rcases (history M).step (topologicalIndex b).val s with h | h
    · exact h.trans hv
    · rw [hv] at h
      exact False.elim (hd' h.2.1)
  have hf := (history M).stays_after s ((topologicalIndex b).val+1) (k*(n*n))
    (by have := (topologicalIndex b).isLt;omega) (by rw [hs];omega)
  unfold exitVertex state
  rw [hf,hs]
  exact topologicalEquiv.symm_apply_apply b

/-- An actual departure from a diagonal port must be the seam edge. -/
theorem diagonal_step_data {b c : Black k n} (hb : b.2.1=b.2.2)
    (hc : c.2.1.val ≤ c.2.2.val) (he : networkStep b c) :
    c.1.val=b.1.val+1 ∧ c.2.1.val=0 ∧ c.2.2=b.2.2 := by
  change (b.1=c.1 ∧ ((c.2.1.val=b.2.1.val+1 ∧ c.2.2=b.2.2) ∨
    (c.2.1=b.2.1 ∧ c.2.2.val+1=b.2.2.val))) ∨
    (c.1.val=b.1.val+1 ∧ b.2.1=b.2.2 ∧ c.2.1.val=0 ∧ c.2.2=b.2.2) at he
  rcases he with ⟨_,⟨hi,hj⟩|⟨hi,hj⟩⟩ | ⟨ht,_,hi,hj⟩
  · have h := congrArg Fin.val hb
    have h' := congrArg Fin.val hj
    omega
  · have h := congrArg Fin.val hb
    have h' := congrArg Fin.val hi
    omega
  · exact ⟨ht,hi,hj⟩

theorem domain_before_exit (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (ht : b.1.val<(exitStage M s).val) :
    referenceActive α b := by
  by_contra hd
  have hf := visits_not_domain_exit M s b hv hd
  have he : (exitStage M s).val=b.1.val := congrArg (fun c : Black k n => c.1.val) hf
  omega

theorem diagonal_not_domain_at_exit (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (b : Black k n) (hv : Visits M s b) (hi : b.2.1=b.2.2)
    (ht : b.1=exitStage M s) : ¬referenceActive α b := by
  intro hd
  have hs := diagonal_step_data hi (next_valid M b hd) (visits_step M s b hv hd)
  have hb := visits_stage_le_exit M s (next M b) (visits_next M s b hv hd)
  have he := congrArg Fin.val ht
  omega

/-- Deterministic panel entries: cross the next seam after the exact number
of ordinary arcs in the current panel. No panel routing is assumed. -/
def entry (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) : Nat → Black k n
  | 0 => topologicalEquiv.symm s.val
  | t+1 => next M (iterate M (entry M s t).2.2.val (entry M s t))

def inputPort (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α) : Nat :=
  (entry M s t).2.2.val

def panelEnd (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α) : Black k n :=
  iterate M (inputPort M t s) (entry M s t)

def outputPort (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α) : Nat :=
  (panelEnd M t s).2.1.val

theorem entry_data (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α)
    (t : Nat) (ht : t ≤ (exitStage M s).val) :
    Visits M s (entry M s t) ∧ (entry M s t).1.val=t ∧ (entry M s t).2.1.val=0 := by
  induction t with
  | zero =>
    have hs := (reference_only_sources hk ha (topologicalEquiv.symm s.val)).mp s.property
    exact ⟨source_visits M s,hs.1,hs.2.1⟩
  | succ t ih =>
    obtain ⟨hv,he,hi⟩ := ih (by omega)
    obtain ⟨hvis,hpanel,hdiff,hvalid,_⟩ :=
      iterate_panel M s (entry M s t) hv hi (entry M s t).2.2.val (le_refl _)
    have hdiag : (panelEnd M t s).2.1=(panelEnd M t s).2.2 := Fin.ext (by
      change (iterate M (entry M s t).2.2.val (entry M s t)).2.1.val =
        (iterate M (entry M s t).2.2.val (entry M s t)).2.2.val
      omega)
    have hp : (panelEnd M t s).1.val=t := (congrArg Fin.val hpanel).trans he
    have hdom := domain_before_exit M s (panelEnd M t s) hvis (by omega)
    have hseam := diagonal_step_data hdiag (next_valid M _ hdom) (visits_step M s _ hvis hdom)
    change Visits M s (next M (panelEnd M t s)) ∧ _
    exact ⟨visits_next M s _ hvis hdom,by change (next M (panelEnd M t s)).1.val=t+1;omega,
      hseam.2.1⟩

/-- The concrete path chosen on each panel reached by each source. -/
def route (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α)
    (ht : t ≤ (exitStage M s).val) : TriangularPaths.Path (inputPort M t s) :=
  panelPath M s (entry M s t) (entry_data hk ha M s t ht).1 (entry_data hk ha M s t ht).2.2

@[simp] theorem route_sink (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α)
    (ht : t ≤ (exitStage M s).val) : (route hk ha M t s ht).sink=outputPort M t s := by
  simp only [route,panelPath,TriangularPaths.Path.sink,Nat.zero_le,ite_true,Nat.sub_zero]
  rfl

theorem route_disjoint (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) {s q : Source (n:=n) α} (hsq : s≠q)
    (hts : t ≤ (exitStage M s).val) (htq : t ≤ (exitStage M q).val) :
    (route hk ha M t s hts).Disjoint (route hk ha M t q htq) := by
  exact panelPath_disjoint M hsq _ _ (entry_data hk ha M s t hts).1
    (entry_data hk ha M q t htq).1 (entry_data hk ha M s t hts).2.2
    (entry_data hk ha M q t htq).2.2
    (Fin.ext ((entry_data hk ha M s t hts).2.1.trans (entry_data hk ha M q t htq).2.1.symm))


theorem panelEnd_data (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α)
    (ht : t≤(exitStage M s).val) :
    Visits M s (panelEnd M t s) ∧ (panelEnd M t s).1.val=t ∧
    (panelEnd M t s).2.1=(panelEnd M t s).2.2 := by
  obtain ⟨hv,hp,hi⟩ := entry_data hk ha M s t ht
  obtain ⟨hvis,hpanel,hdiff,hvalid,_⟩ :=
    iterate_panel M s (entry M s t) hv hi (inputPort M t s) (le_refl _)
  refine ⟨hvis,(congrArg Fin.val hpanel).trans hp,Fin.ext ?_⟩
  change (iterate M (entry M s t).2.2.val (entry M s t)).2.1.val =
    (iterate M (entry M s t).2.2.val (entry M s t)).2.2.val
  change (iterate M (entry M s t).2.2.val (entry M s t)).2.2.val -
    (iterate M (entry M s t).2.2.val (entry M s t)).2.1.val =
    (entry M s t).2.2.val-(entry M s t).2.2.val at hdiff
  dsimp only [inputPort] at hvalid
  omega

/-- The input port on the following panel is exactly the output port on
the present one, by the literal connector edge of the graph. -/
theorem continuing_port (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α)
    (ht : t<(exitStage M s).val) : inputPort M (t+1) s=outputPort M t s := by
  obtain ⟨hv,hp,hi⟩ := panelEnd_data hk ha M t s (Nat.le_of_lt ht)
  have hd := domain_before_exit M s _ hv (by omega)
  have hs := diagonal_step_data hi (next_valid M _ hd) (visits_step M s _ hv hd)
  change (next M (panelEnd M t s)).2.2.val=(panelEnd M t s).2.1.val
  exact (congrArg Fin.val hs.2.2).trans (congrArg Fin.val hi.symm)

/-- Continuing paths lie above the deleted prefix of seam ports. -/
theorem continuing_prefix (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α)
    (ht : t<(exitStage M s).val) :
    rightAlpha α (panelEnd M t s).1 ≤ outputPort M t s := by
  obtain ⟨hv,hp,hi⟩ := panelEnd_data hk ha M t s (Nat.le_of_lt ht)
  have hd := domain_before_exit M s _ hv (by omega)
  change (panelEnd M t s).2.1.val < (panelEnd M t s).2.2.val ∨
    ((panelEnd M t s).2.1=(panelEnd M t s).2.2 ∧ _ ∧ _) at hd
  rcases hd with hd | hd
  · have := congrArg Fin.val hi
    omega
  · change rightAlpha α (panelEnd M t s).1 ≤ (panelEnd M t s).2.1.val
    simpa only [hi] using hd.2.2

theorem final_sink_data (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    splitBlack α (exitVertex M s) ∧ ¬referenceActive α (exitVertex M s) := by
  have h := ((history M).finish s).property
  have he := (history M).finish_state s
  change Codomain α ((history M).state (k*(n*n)) s) ∧
    ¬Domain α ((history M).state (k*(n*n)) s)
  simpa only [he] using h

theorem panelEnd_at_exit (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    panelEnd M (exitStage M s).val s=exitVertex M s := by
  obtain ⟨hv,hp,hi⟩ := panelEnd_data hk ha M (exitStage M s).val s (le_refl _)
  exact (visits_not_domain_exit M s _ hv
    (diagonal_not_domain_at_exit M s _ hv hi (Fin.ext hp))).symm

/-- Final paths terminate inside precisely the prescribed exit prefix. -/
theorem exit_prefix (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (s : Source (n:=n) α) :
    outputPort M (exitStage M s).val s < rightAlpha α (exitStage M s) := by
  have hf := (active_only_exits hk ha (exitVertex M s)).mp (final_sink_data M s)
  unfold outputPort
  rw [panelEnd_at_exit hk ha]
  simpa only [hf.1] using hf.2

/-- Inactive stages are filled by a zero-height path solely to give the
routing family a total function type. Every used path is the proved route. -/
def routes (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α) :
    TriangularPaths.Path (inputPort M t s) :=
  if ht : t≤(exitStage M s).val then route hk ha M t s ht
  else ⟨fun _ => 0,by simp,by simp⟩

@[simp] theorem routes_active (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (t : Nat) (s : Source (n:=n) α)
    (ht : t≤(exitStage M s).val) : routes hk ha M t s=route hk ha M t s ht := by
  simp only [routes,dif_pos ht]

/-- Concrete graph routing supplies all geometric hypotheses of the
multi-exit ordering theorem, for any increasing enumeration of sources. -/
theorem actual_exits_ordered (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) {N : Nat} (sources : Fin N → Source (n:=n) α)
    (hsources : Function.Injective sources) (hordered : StrictMono (fun i => inputPort M 0 (sources i)))
    {i j : Fin N} (hij : i<j) :
    MultiExitOrder.Before (exitStage M (sources i)).val
      (outputPort M (exitStage M (sources i)).val (sources i))
      (exitStage M (sources j)).val
      (outputPort M (exitStage M (sources j)).val (sources j)) := by
  let β : Nat → Nat := fun t => if ht:t<k then rightAlpha α ⟨t,ht⟩ else 0
  have hc : ∀t s, t<(exitStage M s).val →
      inputPort M (t+1) s=(routes hk ha M t s).sink := by
    intro t s ht
    rw [routes_active hk ha M t s (Nat.le_of_lt ht),route_sink]
    exact continuing_port hk ha M t s ht
  have he : ∀s, (routes hk ha M (exitStage M s).val s).sink<β (exitStage M s).val := by
    intro s
    rw [routes_active hk ha M _ s (le_refl _),route_sink]
    simpa only [β,dif_pos (exitStage M s).isLt] using exit_prefix hk ha M s
  have hp : ∀t s, t<(exitStage M s).val → β t≤(routes hk ha M t s).sink := by
    intro t s ht
    rw [routes_active hk ha M t s (Nat.le_of_lt ht),route_sink]
    have ht' : t<k := Nat.lt_trans ht (exitStage M s).isLt
    have hstage := (panelEnd_data hk ha M t s (Nat.le_of_lt ht)).2.1
    have heq : (panelEnd M t s).1=⟨t,ht'⟩ := Fin.ext hstage
    simpa only [β,dif_pos ht',heq] using continuing_prefix hk ha M t s ht
  have h := MultiExitOrder.panel_paths_exits_ordered
    (fun i => exitStage M (sources i)) (fun t i => inputPort M t (sources i))
    (fun t i => routes hk ha M t (sources i)) β hordered
    (by
      intro t i j hi hj hne
      dsimp only at hi hj ⊢
      rw [routes_active hk ha M _ _ hi,routes_active hk ha M _ _ hj]
      exact route_disjoint hk ha M t (fun h => hne (hsources h)) hi hj)
    (fun t i ht => hc t (sources i) ht) (fun i => he (sources i))
    (fun t i ht => hp t (sources i) ht) hij
  simpa only [routes_active hk ha M _ _ (le_refl _),route_sink] using h


/-- Initial source labels in the increasing port order of the determinant
columns, independently of the reversed-j topological sweep order. -/
def sourceOfIndex (hk : 2≤k) (ha : 1≤firstAlpha α)
    (r : Fin (n-firstAlpha α)) : Source (n:=n) α := by
  let j : Fin n := ⟨firstAlpha α+r.val,by have := r.isLt;omega⟩
  let b : Black k n := (⟨0,by omega⟩,⟨0,by have := j.isLt;omega⟩,j)
  refine ⟨topologicalIndex b,?_⟩
  change referenceActive α (topologicalEquiv.symm (topologicalEquiv b)) ∧
    ¬splitBlack α (topologicalEquiv.symm (topologicalEquiv b))
  rw [Equiv.symm_apply_apply]
  apply (reference_only_sources hk ha b).mpr
  exact ⟨rfl,rfl,by dsimp only [b,j];omega⟩

@[simp] theorem sourceOfIndex_physical (hk : 2≤k) (ha : 1≤firstAlpha α)
    (r : Fin (n-firstAlpha α)) :
    (topologicalEquiv.symm (sourceOfIndex hk ha r).val).2.2.val=firstAlpha α+r.val := by
  simp only [sourceOfIndex,←topologicalEquiv_apply,Equiv.symm_apply_apply]

/-- Inverse source index read from its actual boundary port. -/
def indexOfSource (hk : 2≤k) (ha : 1≤firstAlpha α)
    (s : Source (n:=n) α) : Fin (n-firstAlpha α) :=
  ⟨(topologicalEquiv.symm s.val).2.2.val-firstAlpha α,by
    have h := (reference_only_sources hk ha (topologicalEquiv.symm s.val)).mp s.property
    have hn := (topologicalEquiv.symm s.val).2.2.isLt
    omega⟩

theorem source_index_left (hk : 2≤k) (ha : 1≤firstAlpha α)
    (r : Fin (n-firstAlpha α)) : indexOfSource hk ha (sourceOfIndex hk ha r)=r := by
  apply Fin.ext
  change (topologicalEquiv.symm (sourceOfIndex hk ha r).val).2.2.val-firstAlpha α=r.val
  rw [sourceOfIndex_physical]
  omega

theorem source_index_right (hk : 2≤k) (ha : 1≤firstAlpha α)
    (s : Source (n:=n) α) : sourceOfIndex hk ha (indexOfSource hk ha s)=s := by
  apply Subtype.ext
  apply topologicalEquiv.symm.injective
  have hs := (reference_only_sources hk ha (topologicalEquiv.symm s.val)).mp s.property
  have hr := (reference_only_sources hk ha
    (topologicalEquiv.symm (sourceOfIndex hk ha (indexOfSource hk ha s)).val)).mp
      (sourceOfIndex hk ha (indexOfSource hk ha s)).property
  apply black_label_ext _ _ (Fin.ext (hr.1.trans hs.1.symm)) (hr.2.1.trans hs.2.1.symm)
  rw [sourceOfIndex_physical]
  change firstAlpha α+((topologicalEquiv.symm s.val).2.2.val-firstAlpha α)=_
  omega

/-- The exact canonical source enumeration, proved bijective. -/
def sourceEquiv (hk : 2≤k) (ha : 1≤firstAlpha α) :
    Fin (n-firstAlpha α) ≃ Source (n:=n) α :=
  ⟨sourceOfIndex hk ha,indexOfSource hk ha,source_index_left hk ha,source_index_right hk ha⟩

@[simp] theorem initial_port (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) (r : Fin (n-firstAlpha α)) :
    inputPort M 0 (sourceEquiv hk ha r)=firstAlpha α+r.val := sourceOfIndex_physical hk ha r

theorem initial_port_strictMono (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) :
    StrictMono (fun r => inputPort M 0 (sourceEquiv (n:=n) hk ha r)) := by
  intro r s hrs
  dsimp only
  rw [initial_port,initial_port]
  exact Nat.add_lt_add_left hrs _

/-- Canonically ordered sources of every actual graph matching terminate
in lexicographically ordered panel/port exits. -/
theorem canonical_exits_ordered (hk : 2≤k) (ha : 1≤firstAlpha α)
    (M : SplitMatchings (n:=n) α) {i j : Fin (n-firstAlpha α)} (hij : i<j) :
    MultiExitOrder.Before (exitStage M (sourceEquiv hk ha i)).val
      (outputPort M (exitStage M (sourceEquiv hk ha i)).val (sourceEquiv hk ha i))
      (exitStage M (sourceEquiv hk ha j)).val
      (outputPort M (exitStage M (sourceEquiv hk ha j)).val (sourceEquiv hk ha j)) :=
  actual_exits_ordered hk ha M (sourceEquiv hk ha) (sourceEquiv hk ha).injective
    (initial_port_strictMono hk ha M) hij

end FanIdentity.Full.GraphRouting
