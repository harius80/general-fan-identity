import FanIdentity.Full.GraphNetwork
import FanIdentity.Full.GlobalPanelDP
import FanIdentity.Full.ChipBounds

/-! Identification of the literal full fan sweep with the product of the
already verified triangular-panel matrices. -/
noncomputable section
namespace FanIdentity.Full.GraphNetwork
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {k n : Nat} {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]

/-- The within-panel part of the topological index is strictly below n². -/
theorem local_index_lt (b : Black k n) :
    n*b.2.1.val+(n-1-b.2.2.val)<n*n := by
  have hi := b.2.1.isLt
  have hj := b.2.2.isLt
  have hm := Nat.mul_le_mul_left n (show b.2.1.val+1≤n by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

theorem later_panel_index {b c : Black k n} (h : c.1.val<b.1.val) :
    topologicalIndex c < topologicalIndex b := by
  change (topologicalIndex c).val<(topologicalIndex b).val
  rw [topologicalIndex_val,topologicalIndex_val]
  have hc := local_index_lt c
  have hm := Nat.mul_le_mul_left (n*n) (show c.1.val+1≤b.1.val by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

/-- Full-network paths cannot travel back to a previous panel. -/
theorem transfer_later_zero (x : Fin k → Nat → Nat → Rˣ) (b c : Black k n)
    (h : c.1.val<b.1.val) : transfer x b c=0 :=
  ChipTransfer.sweep_backward_zero Edge (weight x) edge_forward
    (topologicalIndex b) (topologicalIndex c) (later_panel_index h)

/-- Extend the finite panel data by arbitrary unit values outside the fan;
only indices t≤the target panel enter the composition theorem. -/
def natData (x : Fin k → Nat → Nat → Rˣ) (t i j : Nat) : Rˣ :=
  if ht:t<k then x ⟨t,ht⟩ i j else 1

/-- A total natural-coordinate version of the actual physical transfer. -/
def gridTransfer (x : Fin k → Nat → Nat → Rˣ) (c : Black k n) (t i j : Nat) : R :=
  if ht:t<k then if hi:i<n then if hj:j<n then
    transfer x (⟨t,ht⟩,⟨i,hi⟩,⟨j,hj⟩) c else 0 else 0 else 0

@[simp] theorem gridTransfer_valid (x : Fin k → Nat → Nat → Rˣ) (c : Black k n)
    (t : Fin k) (i j : Fin n) : gridTransfer x c t.val i.val j.val=transfer x (t,i,j) c := by
  simp only [gridTransfer,dif_pos t.isLt,dif_pos i.isLt,dif_pos j.isLt]

@[simp] theorem natData_valid (x : Fin k → Nat → Nat → Rˣ) (t : Fin k) (i j : Nat) :
    natData x t.val i j=x t i j := by simp only [natData,dif_pos t.isLt]

/-- The actual chip product satisfies the precise local panel recursion. -/
theorem gridTransfer_step (x : Fin k → Nat → Nat → Rˣ) (c : Black k n)
    (hc : c.2.1=c.2.2) (t i j : Nat) (ht : t<k) (hij : i<j) (hj : j<n) :
    gridTransfer x c t i j =
      (natData x t (i+1) (j+1) / natData x t (i+1) j : Rˣ)*gridTransfer x c t i (j-1) +
      (natData x t i j / natData x t (i+1) j : Rˣ)*gridTransfer x c t (i+1) j := by
  have hi : i<n := by omega
  have hi1 : i+1<n := by omega
  have hj1 : j-1<n := by omega
  simp only [gridTransfer,natData,dif_pos ht,dif_pos hi,dif_pos hj,dif_pos hi1,dif_pos hj1]
  exact transfer_to_diagonal_dp x (⟨t,ht⟩,⟨i,hi⟩,⟨j,hj⟩) c hij hc

/-- Before the target panel the diagonal boundary is the literal seam
identification, with no residual scalar or endpoint term. -/
theorem gridTransfer_seam (x : Fin k → Nat → Nat → Rˣ) (c : Black k n)
    (t i : Nat) (ht : t<c.1.val) (hi : i<n) :
    gridTransfer x c t i i=gridTransfer x c (t+1) 0 i := by
  have htk : t<k := Nat.lt_trans ht c.1.isLt
  have ht1 : t+1<k := by have := c.1.isLt;omega
  have hn : 0<n := by omega
  simp only [gridTransfer,dif_pos htk,dif_pos ht1,dif_pos hi,dif_pos hn]
  have hne : (⟨t,htk⟩,⟨i,hi⟩,⟨i,hi⟩)≠c := by
    intro he
    have hp := congrArg (fun b : Black k n => b.1.val) he
    dsimp only at hp
    omega
  rw [transfer_diagonal x _ c rfl ht1,if_neg hne,zero_add]
  rfl

/-- On the target panel the outgoing seam cannot return to its target,
so the full network has the exact local Kronecker boundary. -/
theorem gridTransfer_final (x : Fin k → Nat → Nat → Rˣ) (c : Black k n)
    (hc : c.2.1=c.2.2) (i : Nat) (hi : i<n) :
    gridTransfer x c c.1.val i i=(if i=c.2.2.val then 1 else 0) := by
  simp only [gridTransfer,dif_pos c.1.isLt,dif_pos hi]
  let b : Black k n := (c.1,⟨i,hi⟩,⟨i,hi⟩)
  have hdiag : b.2.1=b.2.2 := rfl
  have he : b=c ↔ i=c.2.2.val := by
    constructor
    · intro he
      exact congrArg (fun b : Black k n => b.2.2.val) he
    · intro he
      exact black_label_ext _ _ rfl (he.trans (congrArg Fin.val hc.symm)) he
  change transfer x b c=_
  by_cases ht : c.1.val+1<k
  · rw [transfer_diagonal x b c hdiag ht,transfer_later_zero x (seam b ht) c (by
      change c.1.val<c.1.val+1
      omega),add_zero]
    simp only [he]
  · have hlast : b.1.val+1=k := by have := c.1.isLt;change c.1.val+1=k;omega
    rw [transfer_final_diagonal x b c hdiag hlast]
    simp only [he]

/-- The actual fan sweep from a first-panel source to any diagonal exit
is exactly the ordered product of the literal triangular-panel matrices.
This proves the scheduling/geometric adapter required by the determinant
proof; the product is no longer an assumed network certificate. -/
theorem transfer_eq_panel_frame (x : Fin k → Nat → Nat → Rˣ)
    (t : Fin k) (sink source : Fin n) :
    transfer x (⟨0,by have := t.isLt;omega⟩,⟨0,by have := source.isLt;omega⟩,source) (t,sink,sink) =
      FlagDeterminants.frame (fun u => TriangularNetwork.panelMatrix n (natData x u)) (t.val+1) sink source := by
  let c : Black k n := (t,sink,sink)
  have h := panels_compose n t.val (natData x) sink source (gridTransfer x c)
    (by
      intro u hu i j hij hj
      exact gridTransfer_step x c rfl u i j (by have := t.isLt;omega) hij hj)
    (fun i hi => gridTransfer_final x c rfl i hi)
    (fun u hu i hi => gridTransfer_seam x c u i hu hi)
  have hk : 0<k := by have := t.isLt;omega
  have hn : 0<n := by have := source.isLt;omega
  simpa only [gridTransfer,dif_pos hk,dif_pos hn,dif_pos source.isLt] using h


theorem frame_congr_below (A B : Nat → Matrix (Fin n) (Fin n) R) (r : Nat)
    (h : ∀u, u<r → A u=B u) : FlagDeterminants.frame A r=FlagDeterminants.frame B r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [FlagDeterminants.frame]
    rw [h r (by omega),ih (fun u hu => h u (by omega))]

/-- Natural-indexed form of the scalar adapter used for stacked flag rows. -/
theorem transfer_eq_panel_frame_nat (x : Nat → Nat → Nat → Rˣ)
    (t : Fin k) (sink source : Fin n) :
    PathDeterminants.transfer (SweepNetwork.layers Edge (weight (fun u : Fin k => x u.val)))
      (topologicalIndex (⟨0,by have := t.isLt;omega⟩,⟨0,by have := source.isLt;omega⟩,source))
      (topologicalIndex (t,sink,sink)) =
      FlagDeterminants.frame (fun u => TriangularNetwork.panelMatrix n (x u)) (t.val+1) sink source := by
  have ht := transfer_eq_panel_frame (fun u : Fin k => x u.val) t sink source
  have he := frame_congr_below
    (fun u => TriangularNetwork.panelMatrix n (natData (fun v : Fin k => x v.val) u))
    (fun u => TriangularNetwork.panelMatrix n (x u)) (t.val+1) (by
      intro u hu
      have huk : u<k := by have := t.isLt;omega
      have hx : natData (fun v : Fin k => x v.val) u=x u := by
        funext i j
        simp only [natData,dif_pos huk]
      dsimp only
      rw [hx])
  rw [he] at ht
  exact ht

end FanIdentity.Full.GraphNetwork
