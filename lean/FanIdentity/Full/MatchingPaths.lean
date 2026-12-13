import FanIdentity.Full.GraphSumBridge
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual reference-edge contraction of the split fan. A matching becomes
an injective partial successor map. Its nontrivial edges are precisely the
triangular-network arcs and seam transitions, and they strictly increase an
explicit injective topological index. -/

noncomputable section
namespace FanIdentity.Full
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {k n : Nat} {α : Fin (k+1) → Nat}

/-- Black vertices covered by the reference matching after exit connectors
are removed, before the initial source and final port deletions. -/
def referenceActive (α : Fin (k+1) → Nat) : Black k n → Prop
  | (t,i,j) => i.val < j.val ∨
      (i=j ∧ t.val+1<k ∧ rightAlpha α t ≤ j.val)

theorem splitWhite_full {w : White k n} (h : splitWhite α w) : fullWhite w := by
  cases w with
  | inl d => exact h
  | inr c => exact h.1

theorem referenceBlack_active {w : White k n} (h : splitWhite α w) :
    referenceActive α (referenceBlack w) := by
  cases w with
  | inl d => exact Or.inl h
  | inr c =>
    rcases c with ⟨t,j⟩
    exact Or.inr ⟨rfl,h⟩

theorem referenceActive_has_white (b : {b : Black k n // referenceActive α b}) :
    ∃ w : {w // splitWhite α w}, referenceBlack w.val = b.val := by
  rcases b with ⟨⟨t,i,j⟩,hb⟩
  rcases hb with hij | ⟨hij,ht,hj⟩
  · exact ⟨⟨.inl (t,i,j),hij⟩,rfl⟩
  · subst i
    exact ⟨⟨.inr (t,j),ht,hj⟩,rfl⟩

/-- The proved reference pairing identifies surviving white vertices with
the reference-covered black vertices. -/
def referenceEquiv (α : Fin (k+1) → Nat) :
    {w : White k n // splitWhite α w} ≃ {b : Black k n // referenceActive α b} :=
  Equiv.ofBijective (fun w => ⟨referenceBlack w.val, referenceBlack_active w.property⟩) (by
    constructor
    · intro w w' h
      apply Subtype.ext
      exact congrArg (fun x : {w : White k n // fullWhite w} => x.val) (referenceBlack_injective
        (a₁ := ⟨w.val,splitWhite_full w.property⟩)
        (a₂ := ⟨w'.val,splitWhite_full w'.property⟩) (congrArg Subtype.val h))
    · intro b
      obtain ⟨w,hw⟩ := referenceActive_has_white b
      exact ⟨w,Subtype.ext hw⟩)

@[simp] theorem referenceEquiv_apply (α : Fin (k+1) → Nat)
    (w : {w : White k n // splitWhite α w}) :
    (referenceEquiv α w).val = referenceBlack w.val := rfl

/-- Reference contraction of an actual matching. Fixed points represent
reference dimers; nonfixed points are directed path edges. -/
def contractedSuccessor (M : SplitMatchings (n := n) α) :
    {b : Black k n // referenceActive α b} ≃ {b : Black k n // splitBlack α b} :=
  (referenceEquiv α).symm.trans M.val.symm

/-- The exact network transitions, expressed on actual black-triangle labels. -/
def networkStep : Black k n → Black k n → Prop
  | (t,i,j),(s,u,v) =>
      (t=s ∧ ((u.val=i.val+1 ∧ v=j) ∨ (u=i ∧ v.val+1=j.val))) ∨
      (s.val=t.val+1 ∧ i=j ∧ u.val=0 ∧ v=j)

theorem contracted_edge_shape {w : White k n} {b : Black k n}
    (hw : splitWhite α w) (he : edge b w) :
    b = referenceBlack w ∨ networkStep (referenceBlack w) b := by
  rcases b with ⟨s,u,v⟩
  cases w with
  | inl d =>
    rcases d with ⟨t,i,j⟩
    obtain ⟨ht,he⟩ := he
    subst s
    rcases he with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · left
      exact black_label_ext (t,u,v) (t,i,j) rfl hi.symm hj.symm
    · right
      exact Or.inl ⟨rfl,Or.inl ⟨hi.symm,Fin.ext hj.symm⟩⟩
    · right
      exact Or.inl ⟨rfl,Or.inr ⟨Fin.ext hi.symm,hj.symm⟩⟩
  | inr c =>
    rcases c with ⟨t,j⟩
    rcases he with ⟨ht,hi,hj⟩ | ⟨ht,hi,hj⟩
    · left
      exact black_label_ext (s,u,v) (t,j,j) ht hi hj
    · right
      exact Or.inr ⟨ht,rfl,hi,Fin.ext hj⟩

/-- No other directed edges can arise from a matching. -/
theorem contractedSuccessor_step (M : SplitMatchings (n := n) α)
    (b : {b : Black k n // referenceActive α b}) :
    (contractedSuccessor M b).val = b.val ∨
      networkStep b.val (contractedSuccessor M b).val := by
  let w := (referenceEquiv α).symm b
  have he : edge (M.val.symm w).val w.val := by
    have hh := M.property (M.val.symm w)
    simpa only [Equiv.apply_symm_apply] using hh
  have hh := contracted_edge_shape w.property he
  have hr : referenceBlack w.val = b.val :=
    congrArg Subtype.val ((referenceEquiv α).apply_symm_apply b)
  simpa only [hr] using hh

/-- An injective topological order: panel first, increasing i, decreasing j. -/
def topologicalIndex (b : Black k n) : Fin (k * (n*n)) :=
  finProdFinEquiv (b.1, finProdFinEquiv (b.2.1,b.2.2.rev))

theorem topologicalIndex_injective : Function.Injective (@topologicalIndex k n) := by
  intro b c h
  have h1 := finProdFinEquiv.injective h
  have h2 := finProdFinEquiv.injective (congrArg Prod.snd h1)
  apply black_label_ext b c (congrArg (fun x : Fin k × Fin (n*n) => x.1) h1)
  · have hi := congrArg (fun x : Fin n × Fin n => x.1) h2
    exact congrArg Fin.val hi
  · have hrev := congrArg Prod.snd h2
    have := congrArg Fin.rev hrev
    simpa only [Fin.rev_rev] using congrArg Fin.val this

theorem topologicalIndex_val (b : Black k n) :
    (topologicalIndex b).val = n*n*b.1.val + n*b.2.1.val + (n-1-b.2.2.val) := by
  rcases b with ⟨t,i,j⟩
  simp only [topologicalIndex,finProdFinEquiv_apply_val,Fin.val_rev]
  omega

/-- The concrete transition graph is acyclic, witnessed by a strict finite
index increase along every nontrivial arc. -/
theorem networkStep_increases {b c : Black k n} (h : networkStep b c) :
    (topologicalIndex b).val < (topologicalIndex c).val := by
  rcases b with ⟨t,i,j⟩
  rcases c with ⟨s,u,v⟩
  rw [topologicalIndex_val,topologicalIndex_val]
  have hi := i.isLt
  have hj := j.isLt
  have hu := u.isLt
  have hv := v.isLt
  rcases h with ⟨ht,h⟩ | ⟨ht,hij,hu0,hvj⟩
  · subst s
    rcases h with ⟨hui,hvj⟩ | ⟨hui,hvj⟩
    · subst v
      have hm : n*u.val = n*i.val+n := by rw [hui,Nat.mul_add,Nat.mul_one]
      change n*n*t.val+n*i.val+(n-1-j.val) < n*n*t.val+n*u.val+(n-1-j.val)
      omega
    · subst u
      change n*n*t.val+n*i.val+(n-1-j.val) < n*n*t.val+n*i.val+(n-1-v.val)
      omega
  · subst i
    subst v
    change n*n*t.val+n*j.val+(n-1-j.val) < n*n*s.val+n*u.val+(n-1-j.val)
    have hm : n*n*s.val = n*n*t.val+n*n := by rw [ht,Nat.mul_add,Nat.mul_one]
    have hmul : n*j.val < n*n := Nat.mul_lt_mul_of_pos_left hj (by omega)
    rw [hm,hu0,Nat.mul_zero]
    omega

/-- Thus the successor transport has no nontrivial directed cycles. -/
theorem contractedSuccessor_increases (M : SplitMatchings (n := n) α)
    (b : {b : Black k n // referenceActive α b})
    (hne : (contractedSuccessor M b).val ≠ b.val) :
    (topologicalIndex b.val).val < (topologicalIndex (contractedSuccessor M b).val).val :=
  networkStep_increases ((contractedSuccessor_step M b).resolve_left hne)

/-- The source set is exactly the deleted initial ports. -/
theorem reference_only_sources (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α) (b : Black k n) :
    (referenceActive α b ∧ ¬splitBlack α b) ↔
      b.1.val=0 ∧ b.2.1.val=0 ∧ firstAlpha α ≤ b.2.2.val := by
  rcases b with ⟨t,i,j⟩
  have ht := t.isLt
  simp only [referenceActive,splitBlack]
  constructor
  · intro h
    have hf : i=j ↔ i.val=j.val := Fin.ext_iff
    omega
  · intro h
    have hf : i=j ↔ i.val=j.val := Fin.ext_iff
    omega

/-- Each panel contributes exactly its prescribed prefix of diagonal exits. -/
theorem active_only_exits (hk : 2 ≤ k) (ha : 1 ≤ firstAlpha α) (b : Black k n) :
    (splitBlack α b ∧ ¬referenceActive α b) ↔
      b.2.1=b.2.2 ∧ b.2.2.val < rightAlpha α b.1 := by
  rcases b with ⟨t,i,j⟩
  have ht := t.isLt
  have hz := rightAlpha_last α t
  have hf : i=j ↔ i.val=j.val := Fin.ext_iff
  simp only [referenceActive,splitBlack]
  omega


/-- Conversely, each allowed network step determines an actual split-graph
edge. Validity of its black endpoint excludes impossible outward steps from
a diagonal seam port. -/
theorem networkStep_reference_edge {w : White k n} {b : Black k n}
    (hw : splitWhite α w) (hb : splitBlack α b)
    (h : networkStep (referenceBlack w) b) : edge b w := by
  rcases b with ⟨s,u,v⟩
  have huv : u.val ≤ v.val := hb.1
  cases w with
  | inl d =>
    rcases d with ⟨t,i,j⟩
    have hij : i.val < j.val := hw
    rcases h with ⟨ht,h⟩ | ⟨_,hij',_,_⟩
    · subst s
      rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · exact ⟨rfl,Or.inr (Or.inl ⟨hi.symm,congrArg Fin.val hj.symm⟩)⟩
      · exact ⟨rfl,Or.inr (Or.inr ⟨congrArg Fin.val hi.symm,hj.symm⟩)⟩
    · have := congrArg Fin.val hij'
      omega
  | inr c =>
    rcases c with ⟨t,j⟩
    rcases h with ⟨_,h⟩ | ⟨ht,_,hi,hj⟩
    · rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · have := congrArg Fin.val hj
        omega
      · have := congrArg Fin.val hi
        omega
    · exact Or.inr ⟨ht,hi,congrArg Fin.val hj⟩

/-- Partial injective successor maps on the actual network, with fixed
reference dimers allowed at unused vertices. -/
def ContractedFlows (α : Fin (k+1) → Nat) :=
  {f : {b : Black k n // referenceActive α b} ≃ {b : Black k n // splitBlack α b} //
    ∀ b, (f b).val = b.val ∨ networkStep b.val (f b).val}

def uncontractFlow (f : ContractedFlows (n := n) α) : SplitMatchings (n := n) α := by
  let e := f.val.symm.trans (referenceEquiv α).symm
  refine ⟨e,?_⟩
  intro b
  let r := f.val.symm b
  let w := (referenceEquiv α).symm r
  have hr : referenceBlack w.val = r.val :=
    congrArg Subtype.val ((referenceEquiv α).apply_symm_apply r)
  have hfb : (f.val r).val = b.val := congrArg Subtype.val (f.val.apply_symm_apply b)
  rcases f.property r with hfix | hstep
  · have hbr : b.val = referenceBlack w.val := hfb.symm.trans (hfix.trans hr.symm)
    change edge b.val w.val
    rw [hbr]
    exact referenceBlack_edge w.val
  · apply networkStep_reference_edge w.property b.property
    simpa only [hr,hfb] using hstep

/-- Exact reference-contraction bijection, including its reverse construction. -/
def matchingContractedEquiv (α : Fin (k+1) → Nat) :
    SplitMatchings (n := n) α ≃ ContractedFlows (n := n) α := by
  refine ⟨fun M => ⟨contractedSuccessor M,contractedSuccessor_step M⟩,
    uncontractFlow,?_,?_⟩
  · intro M
    apply Subtype.ext
    apply Equiv.ext
    intro b
    apply Subtype.ext
    simp only [uncontractFlow,contractedSuccessor,Equiv.trans_apply,
      Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Equiv.symm_symm]
  · intro f
    apply Subtype.ext
    apply Equiv.ext
    intro b
    apply Subtype.ext
    simp only [uncontractFlow,contractedSuccessor,Equiv.trans_apply,
      Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Equiv.symm_symm]

/-- The topological index is a bijective ordering of all black labels. -/
def topologicalEquiv : Black k n ≃ Fin (k*(n*n)) :=
  (Equiv.prodCongr (Equiv.refl (Fin k))
    ((Equiv.prodCongr (Equiv.refl (Fin n))
      ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩).trans finProdFinEquiv)).trans
    finProdFinEquiv

@[simp] theorem topologicalEquiv_apply (b : Black k n) :
    topologicalEquiv b = topologicalIndex b := rfl

def orderedMaskEquiv (P : Black k n → Prop) :
    {b // P b} ≃ {v : Fin (k*(n*n)) // P (topologicalEquiv.symm v)} :=
  topologicalEquiv.subtypeEquiv (fun b => by simp only [Equiv.symm_apply_apply])

/-- The successor map directly in the finite linear order expected by the
vertex-sweep path construction. -/
def orderedSuccessor (M : SplitMatchings (n := n) α) :
    {v : Fin (k*(n*n)) // referenceActive α (topologicalEquiv.symm v)} ≃
    {v : Fin (k*(n*n)) // splitBlack α (topologicalEquiv.symm v)} :=
  (orderedMaskEquiv (referenceActive α)).symm.trans
    ((contractedSuccessor M).trans (orderedMaskEquiv (splitBlack α)))

theorem orderedSuccessor_increases (M : SplitMatchings (n := n) α)
    (v : {v : Fin (k*(n*n)) // referenceActive α (topologicalEquiv.symm v)})
    (hne : (orderedSuccessor M v).val ≠ v.val) :
    v.val.val < (orderedSuccessor M v).val.val := by
  let b := (orderedMaskEquiv (referenceActive α)).symm v
  have hbe : topologicalIndex b.val = v.val := by
    exact congrArg Subtype.val ((orderedMaskEquiv (referenceActive α)).apply_symm_apply v)
  have hce : topologicalIndex (contractedSuccessor M b).val =
      (orderedSuccessor M v).val := rfl
  have hne' : (contractedSuccessor M b).val ≠ b.val := by
    intro he
    apply hne
    rw [←hce,he,hbe]
  have h := contractedSuccessor_increases M b hne'
  simpa only [hbe,hce] using h

/-- Logarithmic network arc weight. The fixed and seam edges have score zero. -/
def networkArcScore (H : PanelHeights k) (b c : Black k n) : ℝ :=
  if c=b then 0 else if c.1=b.1 then
    if c.2.1.val=b.2.1.val+1 then
      H b.1 b.2.1.val b.2.2.val - H b.1 (b.2.1.val+1) b.2.2.val
    else H b.1 (b.2.1.val+1) (b.2.2.val+1) - H b.1 (b.2.1.val+1) b.2.2.val
  else 0

/-- Contracting a reference edge gives exactly the triangular network's
ratio weight, proved for every ordinary orientation and seam transition. -/
theorem contracted_edge_score (H : PanelHeights k) {w : White k n} {b : Black k n}
    (he : edge b w) :
    rawEdgeScore H b w - rawEdgeScore H (referenceBlack w) w =
      networkArcScore H (referenceBlack w) b := by
  rcases b with ⟨s,u,v⟩
  cases w with
  | inl d =>
    rcases d with ⟨t,i,j⟩
    obtain ⟨ht,he⟩ := he
    subst s
    have hjj : j.val ≠ j.val+1 := by omega
    rcases he with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · have hui : u=i := Fin.ext hi.symm
      have hvj : v=j := Fin.ext hj.symm
      subst u
      subst v
      simp only [referenceBlack,networkArcScore,ite_true,sub_self]
    · have hvj : v=j := Fin.ext hj.symm
      subst v
      have hui : i ≠ u := by intro h; have := congrArg Fin.val h; omega
      have hne : (t,u,j) ≠ (t,i,j) := by
        intro h
        have := congrArg (fun b : Black k n => b.2.1.val) h
        dsimp only at this
        omega
      have hinc : u.val=i.val+1 := hi.symm
      simp only [referenceBlack,rawEdgeScore,networkArcScore,if_neg hjj,if_neg hui,
        if_neg hne,ite_true,if_pos hinc]
      rw [hinc]
      ring
    · have hui : u=i := Fin.ext hi.symm
      subst u
      have hne : (t,i,v) ≠ (t,i,j) := by
        intro h
        have := congrArg (fun b : Black k n => b.2.2.val) h
        dsimp only at this
        omega
      have hinc : ¬i.val=i.val+1 := by omega
      simp only [referenceBlack,rawEdgeScore,networkArcScore,if_pos hj,if_neg hjj,
        if_neg hne,ite_true,if_neg hinc]
      rw [hj]
      ring
  | inr c =>
    rcases c with ⟨t,j⟩
    rcases he with ⟨ht,hi,hj⟩ | ⟨ht,hi,hj⟩
    · subst s
      have hui : u=j := Fin.ext hi
      have hvj : v=j := Fin.ext hj
      subst u
      subst v
      simp only [rawEdgeScore,referenceBlack,networkArcScore,ite_true,sub_self]
    · have hst : s ≠ t := by intro h; have := congrArg Fin.val h; omega
      have hne : (s,u,v) ≠ (t,j,j) := by
        intro h
        have hp := congrArg (fun b : Black k n => b.1) h
        exact hst hp
      simp only [rawEdgeScore,referenceBlack,networkArcScore,if_neg hne,if_neg hst,sub_self]


def splitReferenceScore (α : Fin (k+1) → Nat) (H : PanelHeights k) : ℝ :=
  ∑ w : {w : White k n // splitWhite α w}, rawEdgeScore H (referenceBlack w.val) w.val

/-- Removing the exit connectors changes no reference score: all those
connector edges have logarithmic weight zero. -/
theorem splitReferenceScore_eq_referenceScore (α : Fin (k+1) → Nat) (H : PanelHeights k) :
    splitReferenceScore (n := n) α H = referenceScore (n := n) H := by
  rw [referenceScore_eq_panel_sum]
  have hscore (w : White k n) : rawEdgeScore H (referenceBlack w) w =
      (match w with | .inl (t,i,j) => -(H t i.val j.val + H t (i.val+1) (j.val+1))
                    | .inr (_,_) => 0) := by
    cases w with
    | inl d =>
      rcases d with ⟨t,i,j⟩
      have hh : j.val ≠ j.val+1 := by omega
      simp only [rawEdgeScore,referenceBlack,if_neg hh,ite_true]
    | inr c => rfl
  unfold splitReferenceScore
  simp_rw [hscore]
  have hs := white_masked_sum (n := n) (k := k) (fun _ i j => i<j)
    (fun t j => t.val+1<k ∧ rightAlpha α t ≤ j)
    (fun t i j => -(H t i j + H t (i+1) (j+1))) (fun _ _ => (0:ℝ))
  simp only [ite_self,Finset.sum_const_zero,add_zero] at hs
  refine hs.trans ?_
  apply Finset.sum_congr rfl
  intro t ht
  unfold PanelIncidence.referenceWeight PanelIncidence.endpointWeight
  simp only [Nat.add_zero,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h:i<j
  · simp only [if_pos h]
  · simp only [if_neg h,neg_zero,add_zero]

/-- Sum of the actual network arc scores selected by the contracted flow. -/
def contractedScore (H : PanelHeights k) (f : ContractedFlows (n := n) α) : ℝ :=
  ∑ b : {b : Black k n // referenceActive α b}, networkArcScore H b.val (f.val b).val

theorem matchingScore_white_reindex (H : PanelHeights k) (M : SplitMatchings (n := n) α) :
    matchingScore (rawEdgeScore H) M =
      ∑ w : {w : White k n // splitWhite α w}, rawEdgeScore H (M.val.symm w).val w.val := by
  have h := M.val.symm.sum_comp (fun b => rawEdgeScore H b.val (M.val b).val)
  simpa only [matchingScore,Equiv.apply_symm_apply] using h.symm

theorem contractedScore_white_reindex (H : PanelHeights k)
    (M : SplitMatchings (n := n) α) :
    contractedScore H (matchingContractedEquiv α M) =
      ∑ w : {w : White k n // splitWhite α w},
        networkArcScore H (referenceBlack w.val) (M.val.symm w).val := by
  have h := (referenceEquiv (n := n) α).sum_comp
    (fun b => networkArcScore H b.val (contractedSuccessor M b).val)
  simpa only [contractedScore,matchingContractedEquiv,Equiv.coe_fn_mk,contractedSuccessor,
    Equiv.trans_apply,Equiv.symm_apply_apply,referenceEquiv_apply] using h.symm

/-- The reference-contraction bijection preserves weight, with exactly the
reference matching score removed. -/
theorem matchingScore_contraction (H : PanelHeights k) (M : SplitMatchings (n := n) α) :
    matchingScore (rawEdgeScore H) M = referenceScore (n := n) H +
      contractedScore H (matchingContractedEquiv α M) := by
  have hd : matchingScore (rawEdgeScore H) M - referenceScore (n := n) H =
      contractedScore H (matchingContractedEquiv α M) := by
    rw [matchingScore_white_reindex,←splitReferenceScore_eq_referenceScore α H,
      contractedScore_white_reindex]
    unfold splitReferenceScore
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    apply contracted_edge_score H
    have he := M.property (M.val.symm w)
    simpa only [Equiv.apply_symm_apply] using he
  linarith

end FanIdentity.Full
