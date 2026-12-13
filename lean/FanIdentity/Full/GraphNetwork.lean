import FanIdentity.Full.MatchingPaths
import FanIdentity.Full.ChipTransfer
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The full, unmasked fan network: the two ordinary triangular arrows and
all connector arrows. The target-dependent source/exit masks are used only
when taking the minor, and are not silently built into the network. -/
noncomputable section
namespace FanIdentity.Full.GraphNetwork
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {k n : Nat} {α : Fin (k+1) → Nat}

def Valid (b : Black k n) : Prop := b.2.1.val ≤ b.2.2.val

def PhysicalEdge (b c : Black k n) : Prop := Valid b ∧ Valid c ∧ networkStep b c

def Edge (u v : Fin (k*(n*n))) : Prop :=
  PhysicalEdge (topologicalEquiv.symm u) (topologicalEquiv.symm v)

theorem edge_forward (u v : Fin (k*(n*n))) (he : Edge u v) : u<v := by
  have h := networkStep_increases he.2.2
  simpa only [←topologicalEquiv_apply,Equiv.apply_symm_apply] using h

theorem reference_valid {b : Black k n} (hb : referenceActive α b) : Valid b := by
  rcases hb with hb | ⟨hb,_,_⟩
  · exact Nat.le_of_lt hb
  · exact Nat.le_of_eq (congrArg Fin.val hb)

/-- Every vertex from which a full-network arrow departs is either in the
reference domain or the target black set. This includes exit ports; no
restriction on arrivals at unused final diagonal vertices is required. -/
theorem physical_source_support (ha : 1≤firstAlpha α) (b c : Black k n)
    (he : PhysicalEdge b c) : referenceActive α b ∨ splitBlack α b := by
  by_cases hd : referenceActive α b
  · exact Or.inl hd
  · right
    have hv := he.1
    have hc := he.2.1
    have hs := he.2.2
    rcases b with ⟨t,i,j⟩
    rcases c with ⟨s,u,v⟩
    change i.val≤j.val at hv
    change u.val≤v.val at hc
    have hij : i=j := Fin.ext (by
      have hn : ¬i.val<j.val := fun h => hd (Or.inl h)
      omega)
    subst i
    change j.val≤j.val ∧ (t.val=0 → j.val=0 → j.val<firstAlpha α) ∧
      (t.val+1=k → j.val=j.val → j.val<lastAlpha α)
    refine ⟨le_refl _,by omega,?_⟩
    intro ht _
    rcases hs with ⟨_,⟨hu,hv⟩|⟨hu,hv⟩⟩ | ⟨hs,_,_,_⟩
    · have := congrArg Fin.val hv
      omega
    · have := congrArg Fin.val hu
      omega
    · have := s.isLt
      omega

theorem edge_source_support (ha : 1≤firstAlpha α) (u v : Fin (k*(n*n))) (he : Edge u v) :
    (referenceActive α (topologicalEquiv.symm u) ∨ splitBlack α (topologicalEquiv.symm u)) ∧ u<v :=
  ⟨physical_source_support ha _ _ he,edge_forward u v he⟩

variable {R : Type*} [CommRing R]

/-- Literal chamber-ratio weights; arbitrary units allow all algebraic
partition/determinant identities to be stated before exponential evaluation. -/
def physicalWeight (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n) : Rˣ :=
  if c.1=b.1 then
    if c.2.1.val=b.2.1.val+1 then x b.1 b.2.1.val b.2.2.val / x b.1 (b.2.1.val+1) b.2.2.val
    else x b.1 (b.2.1.val+1) (b.2.2.val+1) / x b.1 (b.2.1.val+1) b.2.2.val
  else 1

def weight (x : Fin k → Nat → Nat → Rˣ) (u v : Fin (k*(n*n))) : Rˣ :=
  physicalWeight x (topologicalEquiv.symm u) (topologicalEquiv.symm v)

/-- The two legitimate successors of an offdiagonal panel vertex. -/
def down (b : Black k n) (h : b.2.1.val<b.2.2.val) : Black k n :=
  (b.1,⟨b.2.1.val+1,by have := b.2.2.isLt;omega⟩,b.2.2)

def left (b : Black k n) (h : b.2.1.val<b.2.2.val) : Black k n :=
  (b.1,b.2.1,⟨b.2.2.val-1,by have := b.2.2.isLt;omega⟩)

theorem down_ne_left (b : Black k n) (h : b.2.1.val<b.2.2.val) : down b h ≠ left b h := by
  intro he
  have hh := congrArg (fun c : Black k n => c.2.1.val) he
  change b.2.1.val+1=b.2.1.val at hh
  omega

theorem edge_offdiag (b c : Black k n) (h : b.2.1.val<b.2.2.val) :
    PhysicalEdge b c ↔ c=down b h ∨ c=left b h := by
  constructor
  · intro he
    have hs := he.2.2
    change (b.1=c.1 ∧ ((c.2.1.val=b.2.1.val+1 ∧ c.2.2=b.2.2) ∨
      (c.2.1=b.2.1 ∧ c.2.2.val+1=b.2.2.val))) ∨
      (c.1.val=b.1.val+1 ∧ b.2.1=b.2.2 ∧ c.2.1.val=0 ∧ c.2.2=b.2.2) at hs
    rcases hs with ⟨ht,⟨hi,hj⟩|⟨hi,hj⟩⟩ | ⟨_,hi,_,_⟩
    · exact Or.inl (black_label_ext _ _ ht.symm hi (congrArg Fin.val hj))
    · exact Or.inr (black_label_ext _ _ ht.symm (congrArg Fin.val hi) (by dsimp only [left];omega))
    · have := congrArg Fin.val hi
      omega
  · rintro (rfl|rfl)
    · exact ⟨Nat.le_of_lt h,by change b.2.1.val+1≤b.2.2.val;omega,Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨Nat.le_of_lt h,by change b.2.1.val≤b.2.2.val-1;omega,
        Or.inl ⟨rfl,Or.inr ⟨rfl,by change b.2.2.val-1+1=b.2.2.val;omega⟩⟩⟩

@[simp] theorem weight_down (x : Fin k → Nat → Nat → Rˣ) (b : Black k n)
    (h : b.2.1.val<b.2.2.val) :
    physicalWeight x b (down b h) = x b.1 b.2.1.val b.2.2.val / x b.1 (b.2.1.val+1) b.2.2.val := by
  simp only [physicalWeight,down,ite_true]

@[simp] theorem weight_left (x : Fin k → Nat → Nat → Rˣ) (b : Black k n)
    (h : b.2.1.val<b.2.2.val) :
    physicalWeight x b (left b h) = x b.1 (b.2.1.val+1) (b.2.2.val+1) / x b.1 (b.2.1.val+1) b.2.2.val := by
  simp only [physicalWeight,left,ite_true,show ¬b.2.1.val=b.2.1.val+1 by omega,ite_false]

/-- Exact two-neighbor reduction of the full outgoing adjacency sum. -/
theorem outgoing_sum_offdiag (x : Fin k → Nat → Nat → Rˣ) (b : Black k n)
    (h : b.2.1.val<b.2.2.val) (F : Black k n → R) :
    (∑c : Black k n, if PhysicalEdge b c then (physicalWeight x b c : R)*F c else 0) =
      (x b.1 (b.2.1.val+1) (b.2.2.val+1) / x b.1 (b.2.1.val+1) b.2.2.val : Rˣ)*F (left b h) +
      (x b.1 b.2.1.val b.2.2.val / x b.1 (b.2.1.val+1) b.2.2.val : Rˣ)*F (down b h) := by
  have hi : ∀c : Black k n,
      (if PhysicalEdge b c then (physicalWeight x b c : R)*F c else 0) =
      (if c=left b h then (physicalWeight x b (left b h) : R)*F (left b h) else 0) +
      (if c=down b h then (physicalWeight x b (down b h) : R)*F (down b h) else 0) := by
    intro c
    rw [edge_offdiag b c h]
    by_cases hl : c=left b h <;> by_cases hd : c=down b h
    · exact False.elim (down_ne_left b h (hd.symm.trans hl))
    · simp only [hl,if_pos rfl,if_neg (Ne.symm (down_ne_left b h)),or_true,ite_true,add_zero]
    · simp only [hd,if_pos rfl,if_neg (down_ne_left b h),true_or,ite_true,zero_add]
    · simp only [hl,hd,or_self,ite_false,zero_add]
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,weight_left,weight_down]


/-- The only successor of a nonfinal diagonal port is its seam connector. -/
def seam (b : Black k n) (ht : b.1.val+1<k) : Black k n :=
  (⟨b.1.val+1,ht⟩,⟨0,by have := b.2.2.isLt;omega⟩,b.2.2)

theorem edge_diagonal (b c : Black k n) (hi : b.2.1=b.2.2) (ht : b.1.val+1<k) :
    PhysicalEdge b c ↔ c=seam b ht := by
  constructor
  · intro he
    have hc := he.2.1
    have hs := he.2.2
    change (b.1=c.1 ∧ ((c.2.1.val=b.2.1.val+1 ∧ c.2.2=b.2.2) ∨
      (c.2.1=b.2.1 ∧ c.2.2.val+1=b.2.2.val))) ∨
      (c.1.val=b.1.val+1 ∧ b.2.1=b.2.2 ∧ c.2.1.val=0 ∧ c.2.2=b.2.2) at hs
    change c.2.1.val≤c.2.2.val at hc
    have hib := congrArg Fin.val hi
    rcases hs with ⟨_,⟨hu,hv⟩|⟨hu,hv⟩⟩ | ⟨hs,_,hu,hv⟩
    · have := congrArg Fin.val hv
      omega
    · have := congrArg Fin.val hu
      omega
    · exact black_label_ext _ _ (Fin.ext hs) hu (congrArg Fin.val hv)
  · rintro rfl
    exact ⟨Nat.le_of_eq (congrArg Fin.val hi),Nat.zero_le _,Or.inr ⟨rfl,hi,rfl,rfl⟩⟩

theorem edge_final_diagonal (b c : Black k n) (hi : b.2.1=b.2.2) (ht : b.1.val+1=k) :
    ¬PhysicalEdge b c := by
  intro he
  have hc := he.2.1
  have hs := he.2.2
  change (b.1=c.1 ∧ ((c.2.1.val=b.2.1.val+1 ∧ c.2.2=b.2.2) ∨
    (c.2.1=b.2.1 ∧ c.2.2.val+1=b.2.2.val))) ∨
    (c.1.val=b.1.val+1 ∧ b.2.1=b.2.2 ∧ c.2.1.val=0 ∧ c.2.2=b.2.2) at hs
  change c.2.1.val≤c.2.2.val at hc
  have hib := congrArg Fin.val hi
  rcases hs with ⟨_,⟨hu,hv⟩|⟨hu,hv⟩⟩ | ⟨hs,_,_,_⟩
  · have := congrArg Fin.val hv
    omega
  · have := congrArg Fin.val hu
    omega
  · have := c.1.isLt
    omega

@[simp] theorem weight_seam (x : Fin k → Nat → Nat → Rˣ) (b : Black k n)
    (ht : b.1.val+1<k) : physicalWeight x b (seam b ht)=1 := by
  have hne : (seam b ht).1≠b.1 := by
    intro he
    have hh := congrArg Fin.val he
    change b.1.val+1=b.1.val at hh
    omega
  simp only [physicalWeight,if_neg hne]

theorem outgoing_sum_diagonal (x : Fin k → Nat → Nat → Rˣ) (b : Black k n)
    (hi : b.2.1=b.2.2) (ht : b.1.val+1<k) (F : Black k n → R) :
    (∑c : Black k n, if PhysicalEdge b c then (physicalWeight x b c : R)*F c else 0) =F (seam b ht) := by
  simp_rw [edge_diagonal b _ hi ht]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,weight_seam,Units.val_one,one_mul]

theorem outgoing_sum_final (x : Fin k → Nat → Nat → Rˣ) (b : Black k n)
    (hi : b.2.1=b.2.2) (ht : b.1.val+1=k) (F : Black k n → R) :
    (∑c : Black k n, if PhysicalEdge b c then (physicalWeight x b c : R)*F c else 0) =0 := by
  simp only [edge_final_diagonal b _ hi ht,ite_false,Finset.sum_const_zero]

section Transfer
variable [Nontrivial R] [NoZeroDivisors R]

/-- The literal full sweep transfer read in the physical triangle labels. -/
def transfer (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n) : R :=
  PathDeterminants.transfer (SweepNetwork.layers Edge (weight x))
    (topologicalEquiv b) (topologicalEquiv c)

/-- The generic outgoing matrix identity, reindexed to actual fan vertices. -/
theorem transfer_outgoing (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n) :
    transfer x b c=(if b=c then 1 else 0)+
      ∑d : Black k n, if PhysicalEdge b d then (physicalWeight x b d : R)*transfer x d c else 0 := by
  have h := ChipTransfer.sweep_outgoing_entry Edge (weight x) edge_forward
    (topologicalEquiv b) (topologicalEquiv c)
  have heq : topologicalEquiv b=topologicalEquiv c ↔ b=c := topologicalEquiv.injective.eq_iff
  simp only [heq] at h
  have hs := topologicalEquiv.sum_comp (fun v : Fin (k*(n*n)) =>
    (if Edge (topologicalEquiv b) v then (weight x (topologicalEquiv b) v : R) else 0)*
      PathDeterminants.transfer (SweepNetwork.layers Edge (weight x)) v (topologicalEquiv c))
  simp only [Edge,weight,Equiv.symm_apply_apply,ite_mul,zero_mul] at hs
  change _ = ∑v : Fin (k*(n*n)), _ at hs
  change transfer x b c=(if b=c then 1 else 0)+_ at h
  simp only [Edge,weight,Equiv.symm_apply_apply,ite_mul,zero_mul] at h
  rw [←hs] at h
  exact h

/-- Exact outgoing two-arc dynamic program at every offdiagonal vertex. -/
theorem transfer_offdiag (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n)
    (hb : b.2.1.val<b.2.2.val) :
    transfer x b c=(if b=c then 1 else 0)+
      ((x b.1 (b.2.1.val+1) (b.2.2.val+1) / x b.1 (b.2.1.val+1) b.2.2.val : Rˣ)*transfer x (left b hb) c +
       (x b.1 b.2.1.val b.2.2.val / x b.1 (b.2.1.val+1) b.2.2.val : Rˣ)*transfer x (down b hb) c) := by
  rw [transfer_outgoing,outgoing_sum_offdiag x b hb]

/-- At a diagonal target, the interior Kronecker term vanishes, giving
exactly the two-neighbor recurrence used by TriangularDP. -/
theorem transfer_to_diagonal_dp (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n)
    (hb : b.2.1.val<b.2.2.val) (hc : c.2.1=c.2.2) :
    transfer x b c=
      (x b.1 (b.2.1.val+1) (b.2.2.val+1) / x b.1 (b.2.1.val+1) b.2.2.val : Rˣ)*transfer x (left b hb) c +
      (x b.1 b.2.1.val b.2.2.val / x b.1 (b.2.1.val+1) b.2.2.val : Rˣ)*transfer x (down b hb) c := by
  have hne : b≠c := by
    intro he
    rw [he] at hb
    have := congrArg Fin.val hc
    omega
  rw [transfer_offdiag x b c hb,if_neg hne,zero_add]

/-- The diagonal boundary couples adjacent panels by a weight-one seam. -/
theorem transfer_diagonal (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n)
    (hb : b.2.1=b.2.2) (ht : b.1.val+1<k) :
    transfer x b c=(if b=c then 1 else 0)+transfer x (seam b ht) c := by
  rw [transfer_outgoing,outgoing_sum_diagonal x b hb ht]

/-- The last panel has the ordinary Kronecker diagonal boundary. -/
theorem transfer_final_diagonal (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n)
    (hb : b.2.1=b.2.2) (ht : b.1.val+1=k) :
    transfer x b c=(if b=c then 1 else 0) := by
  rw [transfer_outgoing,outgoing_sum_final x b hb ht,add_zero]

end Transfer
end FanIdentity.Full.GraphNetwork
