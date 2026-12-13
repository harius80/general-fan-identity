import FanIdentity.Full.MultiExitOrder
import FanIdentity.Full.RowStacks
import Mathlib.Data.List.Pairwise

set_option autoImplicit false
namespace FanIdentity.Full.MultiExitOrder
open FlagDeterminants

/-- Membership in the literal ordered prefix stack. -/
theorem mem_stackRows {V : Type*} {d : Nat} (C : Fin d → Nat → V)
    (q : Fin d → Nat) (v : V) :
    v ∈ stackRows C q ↔ ∃ t, ∃ r : Fin (q t), C t r.val = v := by
  induction d with
  | zero => simp [stackRows]
  | succ d ih =>
    rw [stackRows, List.mem_append, List.mem_ofFn, ih]
    constructor
    · rintro (⟨r, hr⟩ | ⟨t, r, hr⟩)
      · exact ⟨0, r, hr⟩
      · exact ⟨t.succ, r, hr⟩
    · rintro ⟨t, r, hr⟩
      cases t using Fin.cases with
      | zero => exact Or.inl ⟨r, hr⟩
      | succ t => exact Or.inr ⟨t, r, hr⟩

def exitRows {d : Nat} (q : Fin d → Nat) : List (Nat × Nat) :=
  stackRows (fun t r ↦ (t.val,r)) q

def ExitBefore (a b : Nat × Nat) : Prop := Before a.1 a.2 b.1 b.2

/-- The paper's literal stage-by-stage prefix row list has strictly
increasing stage/port order, including when some stages have no exits. -/
theorem exitRows_pairwise {d : Nat} (q : Fin d → Nat) :
    (exitRows q).Pairwise ExitBefore := by
  induction d with
  | zero => simp [exitRows, stackRows]
  | succ d ih =>
    change (List.ofFn (fun r : Fin (q 0) ↦ ((0 : Nat), r.val)) ++
      stackRows (fun t : Fin d ↦ fun r ↦ (t.val+1,r)) (fun t ↦ q t.succ)).Pairwise ExitBefore
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact Or.inr ⟨rfl, hij⟩
    · have ht := ih (fun t : Fin d ↦ q t.succ)
      have hm := stackRows_map (fun p : Nat × Nat ↦ (p.1+1,p.2))
        (fun t : Fin d ↦ fun r ↦ (t.val,r)) (fun t ↦ q t.succ)
      rw [hm]
      rw [List.pairwise_map]
      apply ht.imp
      intro a b hab
      unfold ExitBefore Before at *
      simp only [Prod.fst, Prod.snd]
      omega
    · intro a ha b hb
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨t, r, rfl⟩ := (mem_stackRows _ _ _).mp hb
      exact Or.inl (by simp)

/-- Retrieving two increasing row indices gives increasing canonical exits. -/
theorem exitRows_get_order {d : Nat} (q : Fin d → Nat)
    (i j : Fin (exitRows q).length) (hij : i < j) :
    ExitBefore ((exitRows q).get i) ((exitRows q).get j) := by
  exact (List.pairwise_iff_get.mp (exitRows_pairwise q)) i j hij

end FanIdentity.Full.MultiExitOrder
