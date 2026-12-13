import FanIdentity.Full.TargetExtraction

namespace FanIdentity.Full.FlagDeterminants

open scoped BigOperators

theorem stackRows_forall {V : Type*} {d : Nat}
    (C : Fin d → Nat → V) (q : Fin d → Nat) (P : V → Prop)
    (hP : ∀ t a, a < q t → P (C t a)) :
    ∀ v, v ∈ stackRows C q → P v := by
  induction d with
  | zero => simp [stackRows]
  | succ d ih =>
    intro v hv
    simp only [stackRows, List.mem_append, List.mem_ofFn] at hv
    rcases hv with ⟨a, rfl⟩ | hv
    · exact hP 0 a.val a.isLt
    · exact ih (fun t => C t.succ) (fun t => q t.succ)
        (fun t a ha => hP t.succ a ha) v hv

/-- Each selected row label is within its own prefix, including empty blocks. -/
theorem rowLabels_bound {d r : Nat} (q : Fin d → Nat) (hq : ∑ t, q t = r)
    (i : Fin r) : (rowLabels q hq i).2 < q (rowLabels q hq i).1 := by
  apply stackRows_forall (fun t a => (t, a)) q (fun z => z.2 < q z.1)
    (fun t a ha => ha) (rowLabels q hq i)
  exact List.get_mem _ _

theorem mem_stackRows {V : Type*} {d : Nat}
    (C : Fin d → Nat → V) (q : Fin d → Nat) {v : V}
    (hv : v ∈ stackRows C q) : ∃ t a, a < q t ∧ C t a = v := by
  induction d with
  | zero => simp [stackRows] at hv
  | succ d ih =>
    simp only [stackRows, List.mem_append, List.mem_ofFn] at hv
    rcases hv with ⟨a, rfl⟩ | hv
    · exact ⟨0, a.val, a.isLt, rfl⟩
    · obtain ⟨t, a, ha, he⟩ := ih (fun t => C t.succ) (fun t => q t.succ) hv
      exact ⟨t.succ, a, ha, he⟩

theorem stackRows_mem_of_lt {V : Type*} {d : Nat}
    (C : Fin d → Nat → V) (q : Fin d → Nat) (t : Fin d) (a : Nat) (ha : a < q t) :
    C t a ∈ stackRows C q := by
  induction d with
  | zero => exact Fin.elim0 t
  | succ d ih =>
    cases t using Fin.cases with
    | zero =>
      rw [stackRows]
      apply List.mem_append_left
      exact List.mem_ofFn.mpr ⟨⟨a, ha⟩, rfl⟩
    | succ t =>
      rw [stackRows]
      apply List.mem_append_right
      exact ih (fun t => C t.succ) (fun t => q t.succ) t ha

theorem rowLabels_surjective_valid {d r : Nat} (q : Fin d → Nat) (hq : ∑ t, q t = r)
    (t : Fin d) (a : Nat) (ha : a < q t) :
    ∃ i : Fin r, rowLabels q hq i = (t, a) := by
  have hm := stackRows_mem_of_lt (fun t a => (t, a)) q t a ha
  obtain ⟨j, hj⟩ := List.get_of_mem hm
  have hlen : (stackRows (fun t a => (t, a)) q).length = r :=
    (stackRows_length _ _).trans hq
  refine ⟨⟨j.val, by rw [← hlen]; exact j.isLt⟩, ?_⟩
  exact hj

theorem stackRows_nodup {V : Type*} {d : Nat}
    (C : Fin d → Nat → V) (q : Fin d → Nat)
    (hinj : ∀ t a t' a', a < q t → a' < q t' → C t a = C t' a' → t = t' ∧ a = a') :
    (stackRows C q).Nodup := by
  induction d with
  | zero => simp [stackRows]
  | succ d ih =>
    rw [stackRows, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · apply List.nodup_ofFn.mpr
      intro a b he
      exact Fin.ext (hinj 0 a.val 0 b.val a.isLt b.isLt he).2
    · apply ih (fun t => C t.succ) (fun t => q t.succ)
      intro t a t' a' ha ha' he
      obtain ⟨ht, haa⟩ := hinj t.succ a t'.succ a' ha ha' he
      exact ⟨Fin.succ_injective _ ht, haa⟩
    · intro v hv w hw he
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hv
      obtain ⟨t, b, hb, rfl⟩ := mem_stackRows _ _ hw
      have ht := (hinj 0 a.val t.succ b a.isLt hb he).1
      have := congrArg Fin.val ht
      simp at this

/-- Selected row labels are all distinct, with no positivity restriction
on the individual block sizes. -/
theorem rowLabels_injective {d r : Nat} (q : Fin d → Nat) (hq : ∑ t, q t = r) :
    Function.Injective (rowLabels q hq) := by
  have hn := stackRows_nodup (fun t a => (t, a)) q
    (by intro t a t' a' ha ha' he; exact Prod.mk.inj he)
  intro i j he
  have hij := hn.get_inj_iff.mp he
  apply Fin.ext
  have hv := Fin.ext_iff.mp hij
  exact hv

end FanIdentity.Full.FlagDeterminants
