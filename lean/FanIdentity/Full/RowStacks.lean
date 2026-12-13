import Mathlib.Data.List.OfFn
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators

section RowLists
variable {V : Type*}

/-- Ordered prefix rows: first frame 0, then frame 1, and so on; within
each frame the rows have indices 0 through `q t - 1`. -/
def stackRows : {d : Nat} → (Fin d → Nat → V) → (Fin d → Nat) → List V
  | 0, _, _ => []
  | d + 1, C, q => List.ofFn (fun r : Fin (q 0) => C 0 r.val) ++
      stackRows (fun t : Fin d => C t.succ) (fun t : Fin d => q t.succ)

/-- Number of common rows at or before a selected frame. -/
def prefixEnd : {d : Nat} → (Fin d → Nat) → Fin d → Nat
  | 0, _, a => a.elim0
  | d + 1, q, a => Fin.cases (q 0)
      (fun t : Fin d => q 0 + prefixEnd (fun u : Fin d => q u.succ) t) a

/-- Increment the requested prefix length by one. -/
def increment {d : Nat} (q : Fin d → Nat) (a : Fin d) : Fin d → Nat :=
  Function.update q a (q a + 1)

theorem increment_apply {d : Nat} (q : Fin d → Nat) (a b : Fin d) :
    increment q a b = if b = a then q b + 1 else q b := by
  by_cases h : b = a
  · subst b; simp [increment]
  · simp [increment, h]

theorem stackRows_length {d : Nat} (C : Fin d → Nat → V) (q : Fin d → Nat) :
    (stackRows C q).length = ∑ t, q t := by
  induction d with
  | zero => simp [stackRows]
  | succ d ih => simp [stackRows, ih, Fin.sum_univ_succ]

theorem stackRows_map {W : Type*} {d : Nat} (f : V → W)
    (C : Fin d → Nat → V) (q : Fin d → Nat) :
    stackRows (fun t r => f (C t r)) q = (stackRows C q).map f := by
  induction d with
  | zero => rfl
  | succ d ih => simp [stackRows, ih, List.map_ofFn, Function.comp_def]

theorem stackRows_zero {d : Nat} (C : Fin d → Nat → V) :
    stackRows C (fun _ => 0) = [] := by
  induction d with
  | zero => rfl
  | succ d ih => simp [stackRows, ih]

theorem stackRows_single {d : Nat} (C : Fin d → Nat → V) (a : Fin d) (l : Nat) :
    stackRows C (fun t => if t = a then l else 0) =
      List.ofFn (fun r : Fin l => C a r.val) := by
  induction d with
  | zero => exact a.elim0
  | succ d ih =>
    cases a using Fin.cases with
    | zero => simp [stackRows, stackRows_zero]
    | succ a =>
      simpa [stackRows, Ne.symm (Fin.succ_ne_zero a)] using
        ih (fun t : Fin d => C t.succ) a

/-- A stack supported at two ordered frames is their literal concatenation. -/
theorem stackRows_two {d : Nat} (C : Fin d → Nat → V) (a b : Fin d)
    (hab : a < b) (l r : Nat) :
    stackRows C (fun t => if t = a then l else if t = b then r else 0) =
      List.ofFn (fun s : Fin l => C a s.val) ++
        List.ofFn (fun s : Fin r => C b s.val) := by
  induction d with
  | zero => exact a.elim0
  | succ d ih =>
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact False.elim (by simp at hab)
      | succ b => simp [stackRows, stackRows_single]
    | succ a =>
      cases b using Fin.cases with
      | zero => exact False.elim (by simp at hab)
      | succ b =>
        simpa [stackRows, Ne.symm (Fin.succ_ne_zero a), Ne.symm (Fin.succ_ne_zero b)] using
          ih (fun t : Fin d => C t.succ) a b (Fin.succ_lt_succ_iff.mp hab)

theorem insertIdx_append_left (L T : List V) (x : V) (a : Nat) (ha : a ≤ L.length) :
    (L ++ T).insertIdx a x = L.insertIdx a x ++ T := by
  induction L generalizing a with
  | nil => simp_all
  | cons v L ih =>
    cases a with
    | zero => simp
    | succ a => simpa using congrArg (List.cons v) (ih a (by simpa using ha))

theorem insertIdx_append_right (L T : List V) (x : V) (a : Nat) :
    (L ++ T).insertIdx (L.length + a) x = L ++ T.insertIdx a x := by
  induction L with
  | nil => simp
  | cons v L ih =>
    change (v :: (L ++ T)).insertIdx (L.length + 1 + a) x =
      v :: (L ++ T.insertIdx a x)
    rw [show L.length + 1 + a = (L.length + a) + 1 by omega,
      List.insertIdx_succ_cons]
    exact congrArg (List.cons v) ih

theorem prefixEnd_le_sum {d : Nat} (q : Fin d → Nat) (a : Fin d) :
    prefixEnd q a ≤ ∑ t, q t := by
  induction d with
  | zero => exact a.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun t => ?_) a
    · simp [prefixEnd, Fin.sum_univ_succ]
    · simpa [prefixEnd, Fin.sum_univ_succ] using Nat.add_le_add_left
        (ih (fun u : Fin d => q u.succ) t) (q 0)

theorem stackRows_increment {d : Nat} (C : Fin d → Nat → V) (q : Fin d → Nat)
    (a : Fin d) :
    stackRows C (increment q a) =
      (stackRows C q).insertIdx (prefixEnd q a) (C a (q a)) := by
  induction d with
  | zero => exact a.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun t => ?_) a
    · simp only [stackRows, prefixEnd, Fin.cases_zero, increment,
        Function.update_self]
      rw [List.ofFn_succ']
      rw [insertIdx_append_left _ _ _ _ (by simp)]
      have he := List.insertIdx_length_self
        (l := List.ofFn (fun r : Fin (q 0) => C 0 r.val)) (x := C 0 (q 0))
      simp only [List.length_ofFn] at he
      rw [he]
      simp [List.concat_eq_append, List.append_assoc]
    · simp only [stackRows, prefixEnd, Fin.cases_succ, increment]
      have htail : (fun u : Fin d => Function.update q t.succ (q t.succ + 1) u.succ) =
          increment (fun u : Fin d => q u.succ) t := by
        funext u
        simp [increment, Function.update_apply, Fin.succ_inj]
      rw [htail, ih]
      simpa only [List.length_ofFn] using
        (insertIdx_append_right
          (List.ofFn (fun r : Fin (q 0) => C 0 r.val))
          (stackRows (fun u : Fin d => C u.succ) (fun u : Fin d => q u.succ))
          (C t.succ (q t.succ)) (prefixEnd (fun u : Fin d => q u.succ) t)).symm

theorem prefixEnd_increment_later {d : Nat} (q : Fin d → Nat)
    (a b : Fin d) (hab : a < b) :
    prefixEnd (increment q b) a = prefixEnd q a := by
  induction d with
  | zero => exact a.elim0
  | succ d ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [prefixEnd, Fin.cases_zero, increment]
      exact Function.update_of_ne (ne_of_lt hab) _ _
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact False.elim (by simp at hab)
      | succ b' =>
        have ht : a' < b' := Fin.succ_lt_succ_iff.mp hab
        have htail : (fun u : Fin d => increment q b'.succ u.succ) =
            increment (fun u : Fin d => q u.succ) b' := by
          funext u
          simp [increment, Function.update_apply, Fin.succ_inj]
        simp only [prefixEnd, Fin.cases_succ, htail]
        rw [ih _ _ _ ht]
        simp [increment, Ne.symm (Fin.succ_ne_zero b')]

theorem ofFn_insertNth {n : Nat} (v : Fin n → V) (p : Fin (n + 1)) (x : V) :
    List.ofFn (p.insertNth x v) = (List.ofFn v).insertIdx p.val x := by
  induction n with
  | zero =>
    have hp : p = 0 := by apply Fin.ext; omega
    subst p
    simp [Fin.insertNth_zero']
  | succ n ih =>
    refine Fin.cases ?_ (fun p' => ?_) p
    · simp [Fin.insertNth_zero']
    · rw [← Fin.cons_self_tail v, Fin.insertNth_succ_cons]
      simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
        List.insertIdx_succ_cons] using congrArg (List.cons (v 0))
          (ih (Fin.tail v) p')

end RowLists

end FanIdentity.Full.FlagDeterminants
