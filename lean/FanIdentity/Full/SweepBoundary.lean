import FanIdentity.Full.SweepInverse

set_option autoImplicit false

namespace FanIdentity.Full.SweepBoundary

open Function SweepPaths

variable {m : ℕ} {D A : Fin m → Prop} [DecidablePred D] [DecidablePred A]

/-- A collision-free sweep using all forward arcs, before imposing the
domain/codomain restrictions of the contracted matching. -/
structure FullHistory (D A : Fin m → Prop) [DecidablePred D] [DecidablePred A] where
  state : ℕ → Sources D A → Fin m
  start : ∀ s, state 0 s = s.val
  distinct : ∀ t, Injective (state t)
  step : ∀ t s, state (t+1) s = state t s ∨
    ((state t s).val = t ∧ state t s < state (t+1) s)
  finish : Sources D A ≃ Sinks D A
  finish_state : ∀ s, state m s = (finish s).val

namespace FullHistory

variable (H : FullHistory D A)

theorem monotone_state (s : Sources D A) : Monotone (fun t => H.state t s) := by
  apply monotone_nat_of_le_succ
  intro t
  rcases H.step t s with hs | hm
  · exact le_of_eq hs.symm
  · exact le_of_lt hm.2

theorem waits_until (s : Sources D A) (t u : ℕ)
    (htu : t ≤ u) (huv : u ≤ (H.state t s).val) : H.state u s = H.state t s := by
  induction u,htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih =>
    have hi := ih (by omega)
    rcases H.step u s with hs | hm
    · exact hs.trans hi
    · rw [hi] at hm
      omega

theorem stays_after (s : Sources D A) (t u : ℕ)
    (htu : t ≤ u) (hvt : (H.state t s).val < t) : H.state u s = H.state t s := by
  induction u,htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih =>
    rcases H.step u s with hs | hm
    · exact hs.trans ih
    · rw [ih] at hm
      omega

/-- A particle ending at a prescribed sink has reached that sink by the
instant when its vertex is processed. -/
theorem sink_at_own_time (s : Sources D A) :
    H.state (H.finish s).val.val s = (H.finish s).val := by
  let v := (H.finish s).val
  have hv : v.val ≤ m := Nat.le_of_lt v.isLt
  have hle : H.state v.val s ≤ v := by
    simpa only [H.finish_state] using H.monotone_state s hv
  by_contra hne
  have hlt : (H.state v.val s).val < v.val :=
    lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
  have hstay := H.stays_after s v.val m hv hlt
  exact hne (hstay.symm.trans (H.finish_state s))

/-- No particle can enter a prescribed source: its own initial particle
is still waiting there until the source's processing time. -/
theorem arrival_not_source (t : ℕ) (s : Sources D A)
    (hm : H.state t s < H.state (t+1) s)
    (ht : (H.state t s).val = t) :
    ¬ (D (H.state (t+1) s) ∧ ¬ A (H.state (t+1) s)) := by
  intro hv
  let q : Sources D A := ⟨H.state (t+1) s,hv⟩
  have htime : t < q.val.val := by
    change (H.state t s).val < (H.state (t+1) s).val at hm
    simpa only [ht] using hm
  have hwait : H.state (t+1) q = q.val := by
    have hq := H.waits_until q 0 (t+1) (Nat.zero_le _)
      (by rw [H.start]; exact Nat.succ_le_of_lt htime)
    exact hq.trans (H.start q)
  have he : s = q := H.distinct (t+1) hwait.symm
  have hbefore : H.state t q = q.val := by
    have hq := H.waits_until q 0 t (Nat.zero_le _)
      (by rw [H.start]; exact Nat.le_of_lt htime)
    exact hq.trans (H.start q)
  have heq : H.state t s = H.state (t+1) s := by rw [he,hbefore,hwait]
  exact (ne_of_lt hm) heq

/-- No particle can depart a prescribed sink: the particle assigned to
finish there already occupies it at the processing instant. -/
theorem departure_not_sink (t : ℕ) (s : Sources D A)
    (hm : H.state t s < H.state (t+1) s)
    (ht : (H.state t s).val = t) :
    ¬ (A (H.state t s) ∧ ¬ D (H.state t s)) := by
  intro hv
  let v : Sinks D A := ⟨H.state t s,hv⟩
  let q := H.finish.symm v
  have hfinish : H.finish q = v := H.finish.apply_symm_apply v
  have hq : H.state t q = H.state t s := by
    have hown := H.sink_at_own_time q
    simpa only [hfinish,show v.val = H.state t s from rfl,ht] using hown
  have he : q = s := H.distinct t hq
  have hfinal : H.state m s = H.state t s := by
    calc H.state m s = H.state m q := congrArg (H.state m) he.symm
         _ = v.val := (H.finish_state q).trans (congrArg Subtype.val hfinish)
         _ = H.state t s := rfl
  have htm : t+1 ≤ m := by have := (H.state t s).isLt; omega
  have hle := H.monotone_state s htm
  change H.state (t+1) s ≤ H.state m s at hle
  rw [hfinal] at hle
  exact (not_le_of_gt hm) hle

/-- It suffices that departures have support. Unsupported dead ends cannot
occur because the terminal state is one of the prescribed sinks. -/
theorem state_support
    (hsource : ∀ t s, H.state t s < H.state (t+1) s →
      D (H.state t s) ∨ A (H.state t s))
    (t : ℕ) (ht : t ≤ m) (s : Sources D A) :
    D (H.state t s) ∨ A (H.state t s) := by
  suffices h : ∀ d t, t+d=m → D (H.state t s) ∨ A (H.state t s) by
    exact h (m-t) t (Nat.add_sub_of_le ht)
  intro d
  induction d with
  | zero =>
    intro t ht
    have he : t = m := by omega
    rw [he,H.finish_state]
    exact Or.inr (H.finish s).property.1
  | succ d ih =>
    intro t ht
    rcases H.step t s with hs | hm
    · have hn := ih (t+1) (by omega)
      rwa [hs] at hn
    · exact hsource t s hm.2

/-- Source/sink restrictions follow from exclusion and support, rather
than being built into the transfer matrix. -/
theorem move_membership (t : ℕ) (s : Sources D A)
    (hm : H.state t s < H.state (t+1) s)
    (ht : (H.state t s).val = t)
    (hu : D (H.state t s) ∨ A (H.state t s))
    (hv : D (H.state (t+1) s) ∨ A (H.state (t+1) s)) :
    D (H.state t s) ∧ A (H.state (t+1) s) := by
  constructor
  · by_contra hd
    exact H.departure_not_sink t s hm ht ⟨hu.resolve_left hd,hd⟩
  · by_contra ha
    exact H.arrival_not_source t s hm ht ⟨hv.resolve_right ha,ha⟩

def toHistory
    (hsupport : ∀ t s, H.state t s < H.state (t+1) s →
      (D (H.state t s) ∨ A (H.state t s)) ∧
      (D (H.state (t+1) s) ∨ A (H.state (t+1) s))) : History D A where
  state := H.state
  start := H.start
  distinct := H.distinct
  finish := H.finish
  finish_state := H.finish_state
  step := by
    intro t s
    rcases H.step t s with hs | hm
    · exact Or.inl hs
    · have hmemb := H.move_membership t s hm.2 hm.1
        (hsupport t s hm.2).1 (hsupport t s hm.2).2
      exact Or.inr ⟨hm.1,hmemb.1,hmemb.2,hm.2⟩

def toHistory_of_source_support
    (hsource : ∀ t s, H.state t s < H.state (t+1) s →
      D (H.state t s) ∨ A (H.state t s)) : History D A :=
  H.toHistory (by
    intro t s hm
    rcases H.step t s with hs | hmove
    · exact False.elim ((ne_of_lt hm) hs.symm)
    · have htm : t+1 ≤ m := by have := (H.state t s).isLt; omega
      exact ⟨hsource t s hm,H.state_support hsource (t+1) htm s⟩)

end FullHistory
end FanIdentity.Full.SweepBoundary
