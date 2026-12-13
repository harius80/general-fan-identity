import FanIdentity.Full.SweepPaths
import FanIdentity.Full.Peeling

/-! Reverse construction from concrete vertex-sweep histories to contracted
partial matchings. No matching is supplied to the history data. -/
noncomputable section
namespace FanIdentity.Full.SweepPaths
open Function
attribute [local instance] Classical.propDecidable
variable {m : Nat} (D A : Fin m → Prop) [DecidablePred D] [DecidablePred A]

/-- A source-labelled, collision-free history of the topological vertex sweep.
Its local move rule and its final sink bijection are independent of matchings. -/
structure History where
  state : Nat → Sources D A → Fin m
  start : ∀ s, state 0 s = s.val
  distinct : ∀ t, Injective (state t)
  step : ∀ t s, state (t+1) s = state t s ∨
    ((state t s).val=t ∧ D (state t s) ∧ A (state (t+1) s) ∧ state t s < state (t+1) s)
  finish : Sources D A ≃ Sinks D A
  finish_state : ∀ s, state m s = (finish s).val

variable {D A}

namespace History
variable (H : History D A)

/-- At a vertex scheduled for the future, a particle must wait. -/
theorem waits_until (s : Sources D A) (t u : Nat)
    (htu : t ≤ u) (huv : u ≤ (H.state t s).val) : H.state u s = H.state t s := by
  induction u,htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih =>
    have hi := ih (by omega)
    rcases H.step u s with hs | hm
    · exact hs.trans hi
    · rw [hi] at hm
      omega

/-- A particle at a vertex whose processing time has passed stays there. -/
theorem stays_after (s : Sources D A) (t u : Nat)
    (htu : t ≤ u) (hvt : (H.state t s).val < t) : H.state u s = H.state t s := by
  induction u,htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih =>
    rcases H.step u s with hs | hm
    · exact hs.trans ih
    · rw [ih] at hm
      omega

theorem source_waits (s : Sources D A) : H.state s.val.val s = s.val := by
  have h := H.waits_until s 0 s.val.val (Nat.zero_le _) (by rw [H.start])
  exact h.trans (H.start s)

def Occupied (v : Fin m) : Prop := ∃ s, H.state v.val s = v

/-- A domain vertex occupied when processed must move: otherwise it would
remain there forever and could not end at a sink. -/
theorem occupied_domain_moves {v : Fin m} (hv : D v) (s : Sources D A)
    (hs : H.state v.val s = v) : H.state (v.val+1) s ≠ v := by
  intro hstay
  have he := H.stays_after s (v.val+1) m (by have := v.isLt; omega)
    (by rw [hstay]; omega)
  have hend : (H.finish s).val = v := (H.finish_state s).symm.trans (he.trans hstay)
  exact (H.finish s).property.2 (hend.symm ▸ hv)

theorem occupied_move_data {v : Fin m} (hv : D v) (s : Sources D A)
    (hs : H.state v.val s = v) :
    A (H.state (v.val+1) s) ∧ v < H.state (v.val+1) s := by
  rcases H.step v.val s with hstay | hmove
  · exact False.elim (H.occupied_domain_moves hv s hs (hstay.trans hs))
  · have hlt := hmove.2.2.2
    rw [hs] at hlt
    exact ⟨hmove.2.2.1,hlt⟩

/-- An unoccupied domain vertex is an unused internal vertex, never a source. -/
theorem unoccupied_in_codomain {v : Fin m} (hv : D v) (ho : ¬H.Occupied v) : A v := by
  by_contra ha
  let s : Sources D A := ⟨v,hv,ha⟩
  exact ho ⟨s,H.source_waits s⟩

def nextValue (v : {v // D v}) : Fin m :=
  if ho : H.Occupied v.val then H.state (v.val.val+1) (Classical.choose ho) else v.val

theorem nextValue_of_occupied (v : {v // D v}) (s : Sources D A)
    (hs : H.state v.val.val s = v.val) : H.nextValue v = H.state (v.val.val+1) s := by
  have ho : H.Occupied v.val := ⟨s,hs⟩
  unfold nextValue
  rw [dif_pos ho]
  have he : Classical.choose ho = s :=
    H.distinct v.val.val ((Classical.choose_spec ho).trans hs.symm)
  rw [he]

@[simp] theorem nextValue_of_unoccupied (v : {v // D v}) (ho : ¬H.Occupied v.val) :
    H.nextValue v = v.val := by simp only [nextValue,dif_neg ho]

theorem nextValue_mem (v : {v // D v}) : A (H.nextValue v) := by
  by_cases ho : H.Occupied v.val
  · rw [H.nextValue_of_occupied v (Classical.choose ho) (Classical.choose_spec ho)]
    exact (H.occupied_move_data v.property _ (Classical.choose_spec ho)).1
  · rw [H.nextValue_of_unoccupied v ho]
    exact H.unoccupied_in_codomain v.property ho

theorem nextValue_forward (v : {v // D v}) (hne : H.nextValue v ≠ v.val) :
    v.val < H.nextValue v := by
  by_cases ho : H.Occupied v.val
  · rw [H.nextValue_of_occupied v (Classical.choose ho) (Classical.choose_spec ho)]
    exact (H.occupied_move_data v.property _ (Classical.choose_spec ho)).2
  · exact False.elim (hne (H.nextValue_of_unoccupied v ho))

/-- Two actual departures cannot have the same arrival vertex: the earlier
particle waits there until the later departure and would collide with it. -/
theorem departure_unique (v u : Fin m) (s q : Sources D A)
    (hs : H.state v.val s = v) (hq : H.state u.val q = u)
    (hvs : v < H.state (v.val+1) s) (huq : u < H.state (u.val+1) q)
    (he : H.state (v.val+1) s = H.state (u.val+1) q) : v = u := by
  by_contra hvu
  have hneq : v.val ≠ u.val := fun h => hvu (Fin.ext h)
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hwait := H.waits_until s (v.val+1) (u.val+1) (by omega)
      (by rw [he]; exact huq)
    have heq : s=q := H.distinct (u.val+1) (hwait.trans he)
    have hwait' := H.waits_until s (v.val+1) u.val (by omega)
      (by rw [he]; exact Nat.le_of_lt huq)
    rw [heq,hq] at hwait'
    rw [heq] at he
    have hh : u = H.state (u.val+1) q := hwait'.trans he
    exact (ne_of_lt huq) hh
  · have hwait := H.waits_until q (u.val+1) (v.val+1) (by omega)
      (by rw [←he]; exact hvs)
    have heq : q=s := H.distinct (v.val+1) (hwait.trans he.symm)
    have hwait' := H.waits_until q (u.val+1) v.val (by omega)
      (by rw [←he]; exact Nat.le_of_lt hvs)
    rw [heq,hs] at hwait'
    rw [heq] at he
    have hh : v = H.state (v.val+1) s := hwait'.trans he.symm
    exact (ne_of_lt hvs) hh

/-- Reconstructed outgoing arrows are injective, including fixed vertices. -/
theorem nextValue_injective : Injective H.nextValue := by
  intro v u he
  apply Subtype.ext
  by_cases hv : H.Occupied v.val <;> by_cases hu : H.Occupied u.val
  · let s := Classical.choose hv
    let q := Classical.choose hu
    have hs := Classical.choose_spec hv
    have hq := Classical.choose_spec hu
    have hvs := (H.occupied_move_data v.property s hs).2
    have huq := (H.occupied_move_data u.property q hq).2
    rw [H.nextValue_of_occupied v s hs,H.nextValue_of_occupied u q hq] at he
    exact H.departure_unique v.val u.val s q hs hq hvs huq he
  · let s := Classical.choose hv
    have hs := Classical.choose_spec hv
    have hvs := (H.occupied_move_data v.property s hs).2
    rw [H.nextValue_of_occupied v s hs,H.nextValue_of_unoccupied u hu] at he
    have hwait := H.waits_until s (v.val.val+1) u.val.val
      (by rw [he] at hvs; exact hvs) (by rw [he])
    exact False.elim (hu ⟨s,hwait.trans he⟩)
  · let q := Classical.choose hu
    have hq := Classical.choose_spec hu
    have huq := (H.occupied_move_data u.property q hq).2
    rw [H.nextValue_of_unoccupied v hv,H.nextValue_of_occupied u q hq] at he
    have hwait := H.waits_until q (u.val.val+1) v.val.val
      (by rw [←he] at huq; exact huq) (by rw [←he])
    exact False.elim (hv ⟨q,hwait.trans he.symm⟩)
  · simpa only [H.nextValue_of_unoccupied v hv,H.nextValue_of_unoccupied u hu] using he

include H in
/-- The independent endpoint bijection gives the exact cardinal balance. -/
theorem domain_card_eq_codomain_card : Fintype.card {v // D v} = Fintype.card {v // A v} := by
  classical
  have hS := Fintype.card_congr H.finish
  have hd := Fintype.card_congr
    (FanIdentity.Full.partitionEquiv D (fun v => D v ∧ A v) (fun h => h.1))
  have ha := Fintype.card_congr
    (FanIdentity.Full.partitionEquiv A (fun v => D v ∧ A v) (fun h => h.2))
  have es : {v : Fin m // D v ∧ ¬(D v ∧ A v)} ≃ Sources D A :=
    Equiv.subtypeEquivRight (fun v => by tauto)
  have et : {v : Fin m // A v ∧ ¬(D v ∧ A v)} ≃ Sinks D A :=
    Equiv.subtypeEquivRight (fun v => by tauto)
  rw [Fintype.card_sum,Fintype.card_congr es] at hd
  rw [Fintype.card_sum,Fintype.card_congr et] at ha
  omega

/-- The reconstructed partial successor map is a bijection with the required
boundary domain/codomain; surjectivity is proved from finite balance. -/
def reconstruct : {v // D v} ≃ {v // A v} :=
  Equiv.ofBijective (fun v => ⟨H.nextValue v,H.nextValue_mem v⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,H.domain_card_eq_codomain_card⟩
    intro u v h
    exact H.nextValue_injective (congrArg Subtype.val h))

@[simp] theorem reconstruct_apply (v : {v // D v}) :
    (H.reconstruct v).val = H.nextValue v := rfl

theorem reconstruct_forward (v : {v // D v}) (hne : (H.reconstruct v).val ≠ v.val) :
    v.val < (H.reconstruct v).val := H.nextValue_forward v hne

/-- Sweeping the reconstructed partial bijection recovers every state of
the original concrete history, rather than merely its endpoint. -/
theorem sweep_reconstruct (t : Nat) (s : Sources D A) :
    sweep D A H.reconstruct t s = H.state t s := by
  induction t with
  | zero => exact (H.start s).symm
  | succ t ih =>
    simp only [sweep,ih]
    by_cases ht : (H.state t s).val=t
    · rw [if_pos ht]
      by_cases hd : D (H.state t s)
      · rw [advance,dif_pos hd]
        change H.nextValue ⟨H.state t s,hd⟩ = H.state (t+1) s
        have hn := H.nextValue_of_occupied ⟨H.state t s,hd⟩ s (by simp only [ht])
        simpa only [ht] using hn
      · rw [advance,dif_neg hd]
        rcases H.step t s with h | h
        · exact h.symm
        · exact False.elim (hd h.2.1)
    · rw [if_neg ht]
      rcases H.step t s with h | h
      · exact h.symm
      · exact False.elim (ht h.1)

end History


/-- A partial matching whose nonreference arrows are topologically forward. -/
def OrderedFlows (D A : Fin m → Prop) :=
  {f : {v // D v} ≃ {v // A v} //
    ∀ v, (f v).val ≠ v.val → v.val < (f v).val}

/-- The previously proved forward sweep, packaged as independent history data. -/
def historyOfFlow (f : {v // D v} ≃ {v // A v})
    (hf : ∀ v, (f v).val ≠ v.val → v.val < (f v).val) : History D A where
  state := sweep D A f
  start := fun _ => rfl
  distinct := sweep_injective D A f
  finish := endpointEquiv D A f hf
  finish_state := fun _ => rfl
  step := by
    intro t s
    by_cases ht : (sweep D A f t s).val=t
    · by_cases hd : D (sweep D A f t s)
      · right
        refine ⟨ht,hd,?_,?_⟩
        · simpa only [sweep,if_pos ht,advance,dif_pos hd] using
            (f ⟨sweep D A f t s,hd⟩).property
        · simpa only [sweep,if_pos ht,advance,dif_pos hd] using
            hf ⟨sweep D A f t s,hd⟩ (occupied_not_fixed D A f t s ht hd)
      · left
        simp only [sweep,if_pos ht,advance,dif_neg hd]
    · left
      simp only [sweep,if_neg ht]

/-- The history's state array determines the endpoint equivalence as well. -/
@[ext] theorem History.ext_state {H K : History D A} (h : H.state=K.state) : H=K := by
  cases H with
  | mk z hs hi ht e he =>
    cases K with
    | mk z' hs' hi' ht' e' he' =>
      dsimp only at h
      subst z'
      have hf : e=e' := by
        apply Equiv.ext
        intro s
        apply Subtype.ext
        exact (he s).symm.trans (he' s)
      subst e'
      rfl

/-- Reconstructing a forward sweep recovers the original partial matching,
including the unvisited reference dimers. -/
theorem reconstruct_historyOfFlow (f : {v // D v} ≃ {v // A v})
    (hf : ∀ v, (f v).val ≠ v.val → v.val < (f v).val) :
    (historyOfFlow f hf).reconstruct = f := by
  let H := historyOfFlow f hf
  apply Equiv.ext
  intro v
  apply Subtype.ext
  change H.nextValue v = (f v).val
  by_cases ho : H.Occupied v.val
  · let s := Classical.choose ho
    have hs := Classical.choose_spec ho
    rw [H.nextValue_of_occupied v s hs]
    change sweep D A f (v.val.val+1) s = (f v).val
    change sweep D A f v.val.val s = v.val at hs
    simp only [sweep,hs,↓reduceIte,advance,dif_pos v.property]
  · rw [H.nextValue_of_unoccupied v ho]
    by_contra hne
    have hne' : (f v).val ≠ v.val := Ne.symm hne
    obtain ⟨s,hs⟩ := nonfixed_vertex_occupied D A f hf v hne'
    exact ho ⟨s,hs⟩

/-- Both directions recover every state, not only the unordered collection
of traversed edges. -/
theorem historyOfFlow_reconstruct (H : History D A) :
    historyOfFlow H.reconstruct H.reconstruct_forward = H := by
  apply History.ext_state
  funext t s
  exact H.sweep_reconstruct t s

/-- The full two-sided matching/history correspondence for a topologically
ordered finite graph. Both inverse laws are proved. -/
def orderedFlowHistoryEquiv (D A : Fin m → Prop) [DecidablePred D] [DecidablePred A] :
    OrderedFlows D A ≃ History D A := by
  refine ⟨fun f => historyOfFlow f.val f.property,
    fun H => ⟨H.reconstruct,H.reconstruct_forward⟩,?_,?_⟩
  · intro f
    apply Subtype.ext
    exact reconstruct_historyOfFlow f.val f.property
  · exact historyOfFlow_reconstruct

noncomputable instance orderedFlowsFintype (D A : Fin m → Prop) : Fintype (OrderedFlows D A) := by
  classical
  unfold OrderedFlows
  infer_instance

/-- Finiteness of concrete histories follows from the proved correspondence,
even though state arrays are represented on all natural times. -/
noncomputable instance historyFintype (D A : Fin m → Prop)
    [DecidablePred D] [DecidablePred A] : Fintype (History D A) :=
  Fintype.ofEquiv (OrderedFlows D A) (orderedFlowHistoryEquiv D A)

end FanIdentity.Full.SweepPaths
