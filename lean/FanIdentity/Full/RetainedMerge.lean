import FanIdentity.Full.ConnectorMerge
import FanIdentity.Full.Peeling

/-! The seam-merged graph G_p of the paper, constructed directly from the
retained split graph. Strict positivity removes the only possible overlap
of connector endpoint pairs (the common-origin upper triangles). -/
noncomputable section
namespace FanIdentity.Full.RetainedMerge
attribute [local instance] Classical.propDecidable
variable {k n : Nat} {α : Fin (k+1) → Nat}

abbrev RetainedBlackVertex (α : Fin (k+1) → Nat) := {b : Black k n // retainedBlack α b}
abbrev OrdinaryWhite (α : Fin (k+1) → Nat) := {d : Black k n // retainedWhite α (.inl d)}
abbrev Connector (α : Fin (k+1) → Nat) :=
  {c : Fin k × Fin n // c.1.val+1<k ∧ rightAlpha α c.1≤c.2.val}

/-- Separate the ordinary triangles from the actual retained connectors. -/
def whiteEquiv (α : Fin (k+1) → Nat) :
    {w : White k n // retainedWhite α w} ≃ OrdinaryWhite (n:=n) α ⊕ Connector (n:=n) α where
  toFun w := match w with
    | ⟨.inl d,h⟩ => .inl ⟨d,h⟩
    | ⟨.inr c,h⟩ => .inr ⟨c,h⟩
  invFun w := match w with
    | .inl d => ⟨.inl d.val,d.property⟩
    | .inr c => ⟨.inr c.val,c.property⟩
  left_inv w := by rcases w with ⟨w,h⟩;cases w <;> rfl
  right_inv w := by cases w <;> rfl

variable (hpos : ∀t : Fin (k+1), 0<α t)

def nextPanel (c : Connector (n:=n) α) : Fin k := ⟨c.val.1.val+1,c.property.1⟩

theorem alpha_next (c : Connector (n:=n) α) :
    leftAlpha α (nextPanel c)=rightAlpha α c.val.1 := by
  unfold leftAlpha rightAlpha
  congr 1

/-- The left copy of the black vertex identified at a retained seam. -/
def leftEndpoint (c : Connector (n:=n) α) : RetainedBlackVertex (n:=n) α := by
  refine ⟨(c.val.1,c.val.2,c.val.2),le_refl _,?_,?_,?_⟩
  · intro ht
    exact ⟨c.property.2,by simpa only [Nat.sub_self] using hpos c.val.1.castSucc⟩
  · intro _
    exact Or.inr c.property.2
  · intro ht
    exact False.elim (by have := c.property.1;omega)

/-- The right copy of the same seam black vertex. -/
def rightEndpoint (c : Connector (n:=n) α) : RetainedBlackVertex (n:=n) α := by
  have hn : 0<n := by have := c.val.2.isLt;omega
  refine ⟨(nextPanel c,⟨0,hn⟩,c.val.2),Nat.zero_le _,?_,?_,?_⟩
  · intro ht
    exact False.elim (by change c.val.1.val+1=0 at ht;omega)
  · intro _
    left
    change leftAlpha α (nextPanel c)≤c.val.2.val-0
    simpa only [alpha_next,Nat.sub_zero] using c.property.2
  · intro _
    refine ⟨hpos (nextPanel c).succ,?_⟩
    change leftAlpha α (nextPanel c)≤c.val.2.val-0
    simpa only [alpha_next,Nat.sub_zero] using c.property.2

def endpoint (c : Connector (n:=n) α) : Bool → RetainedBlackVertex (n:=n) α
  | false => leftEndpoint hpos c
  | true => rightEndpoint hpos c

theorem leftEndpoint_injective : Function.Injective (leftEndpoint (n:=n) hpos) := by
  intro c d he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun b : RetainedBlackVertex (n:=n) α => b.val.1) he
  · exact congrArg (fun b : RetainedBlackVertex (n:=n) α => b.val.2.2) he

theorem rightEndpoint_injective : Function.Injective (rightEndpoint (n:=n) hpos) := by
  intro c d he
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have ht := congrArg (fun b : RetainedBlackVertex (n:=n) α => b.val.1.val) he
    change c.val.1.val+1=d.val.1.val+1 at ht
    omega
  · exact congrArg (fun b : RetainedBlackVertex (n:=n) α => b.val.2.2) he

/-- Strict positivity prevents an upper triangle from being both the left
and right endpoint of retained seams; the would-be overlap is U_{0,0}. -/
theorem left_ne_right (c d : Connector (n:=n) α) : leftEndpoint hpos c≠rightEndpoint hpos d := by
  intro he
  have hi := congrArg (fun b : RetainedBlackVertex (n:=n) α => b.val.2.1.val) he
  change c.val.2.val=0 at hi
  have hb := c.property.2
  have hp := hpos c.val.1.succ
  change 0<rightAlpha α c.val.1 at hp
  omega

def pairs : ConnectorMerge.Pairs (RetainedBlackVertex (n:=n) α) (Connector (n:=n) α) where
  endpoint := endpoint hpos
  injective := by
    rintro ⟨c,s⟩ ⟨d,t⟩ he
    cases s <;> cases t
    · have hc := leftEndpoint_injective hpos he
      exact Prod.ext hc rfl
    · exact False.elim (left_ne_right hpos c d he)
    · exact False.elim (left_ne_right hpos d c he.symm)
    · have hc := rightEndpoint_injective hpos he
      exact Prod.ext hc rfl

/-- The split graph after separating its two kinds of white vertices. -/
def splitEdge (b : RetainedBlackVertex (n:=n) α)
    (w : OrdinaryWhite (n:=n) α ⊕ Connector (n:=n) α) : Prop :=
  edge b.val ((whiteEquiv α).symm w).val

/-- A connector has exactly the two endpoint copies specified above. -/
theorem connector_edges (b : RetainedBlackVertex (n:=n) α) (c : Connector (n:=n) α) :
    splitEdge b (.inr c) ↔ ∃s, b=(pairs hpos).endpoint c s := by
  change edge b.val (.inr c.val) ↔ _
  constructor
  · intro he
    rcases he with ⟨ht,hi,hj⟩ | ⟨ht,hi,hj⟩
    · refine ⟨false,Subtype.ext ?_⟩
      exact black_label_ext _ _ ht hi hj
    · refine ⟨true,Subtype.ext ?_⟩
      exact black_label_ext _ _ (Fin.ext ht) hi hj
  · rintro ⟨s,rfl⟩
    cases s
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl,rfl⟩

/-- The literal seam-merged black vertex type: untouched upper triangles,
and one black vertex for each retained seam pair. -/
abbrev MergedBlack := (pairs (n:=n) hpos).MergedBlack

def mergedEdge : MergedBlack (n:=n) hpos → OrdinaryWhite (n:=n) α → Prop :=
  (pairs hpos).MergedEdge splitEdge

/-- Perfect matchings of the actual seam-merged graph G_p. -/
def MergedMatchings :=
  {M : MergedBlack (n:=n) hpos ≃ OrdinaryWhite (n:=n) α // ∀b, mergedEdge hpos b (M b)}

/-- The split matching with ordinary triangles and connectors made explicit. -/
def separatedMatching (M : RetainedMatchings (n:=n) α) :
    RetainedBlackVertex (n:=n) α ≃ OrdinaryWhite (n:=n) α ⊕ Connector (n:=n) α :=
  M.val.trans (whiteEquiv α)

theorem separatedMatching_edge (M : RetainedMatchings (n:=n) α) (b : RetainedBlackVertex (n:=n) α) :
    splitEdge b (separatedMatching M b) := by
  unfold splitEdge separatedMatching
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact M.property b

/-- Explicitly merge every seam pair in an actual split matching. -/
def mergeMatching (M : RetainedMatchings (n:=n) α) : MergedMatchings (n:=n) hpos :=
  ⟨(pairs hpos).matching splitEdge (connector_edges hpos) (separatedMatching M)
      (separatedMatching_edge M),
    (pairs hpos).matching_edge splitEdge (connector_edges hpos) (separatedMatching M)
      (separatedMatching_edge M)⟩

/-- The paper's merged graph has a perfect matching whenever the equivalent
split tiling graph does. No connectivity or quotient-identification premise
is assumed: its endpoint pairs and merged incidence graph are explicit. -/
theorem merged_nonempty (h : Nonempty (RetainedMatchings (n:=n) α)) :
    Nonempty (MergedMatchings (n:=n) hpos) := by
  obtain ⟨M⟩ := h
  exact ⟨mergeMatching hpos M⟩

end FanIdentity.Full.RetainedMerge
