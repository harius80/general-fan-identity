import FanIdentity.Full.PathDeterminants
import Mathlib.Data.Fintype.EquivFin

/-!
# Topological sweeps of contracted partial matchings

A reference-contracted matching is a bijection between two subsets of
vertices. Fixed points are unused reference dimers; all other arrows
increase the vertex's topological index. The source set is `D \ A` and
the sink set is `A \ D`. Sweeping a vertex moves its (unique) particle
along the matching arrow, if present.
-/

set_option autoImplicit false

namespace FanIdentity.Full.SweepPaths

open Function

variable {m : ℕ} (D A : Fin m → Prop) [DecidablePred D] [DecidablePred A]

abbrev Sources := {v : Fin m // D v ∧ ¬A v}
abbrev Sinks := {v : Fin m // A v ∧ ¬D v}

variable (f : {v // D v} ≃ {v // A v})

def advance (v : Fin m) : Fin m := if h : D v then (f ⟨v,h⟩).val else v

def sweep : ℕ → Sources D A → Fin m
  | 0,s => s.val
  | t+1,s =>
      let v := sweep t s
      if v.val = t then advance D A f v else v

theorem sweep_origin (t : ℕ) (s : Sources D A) :
    sweep D A f t s = s.val ∨
      ∃ u : {v // D v}, u.val.val < t ∧ (f u).val = sweep D A f t s := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    simp only [sweep]
    by_cases hv : (sweep D A f t s).val = t
    · rw [if_pos hv]
      by_cases hd : D (sweep D A f t s)
      · rw [advance,dif_pos hd]
        exact Or.inr ⟨⟨sweep D A f t s,hd⟩,by simpa [hv],rfl⟩
      · rw [advance,dif_neg hd]
        rcases ih with h | ⟨u,hu,heq⟩
        · exact Or.inl h
        · exact Or.inr ⟨u,by omega,heq⟩
    · rw [if_neg hv]
      rcases ih with h | ⟨u,hu,heq⟩
      · exact Or.inl h
      · exact Or.inr ⟨u,by omega,heq⟩

/-- An occupied vertex at its processing time can never be a fixed point
of the matching: that would give it a second incoming source/arrow. -/
theorem occupied_not_fixed (t : ℕ) (s : Sources D A)
    (hv : (sweep D A f t s).val = t) (hd : D (sweep D A f t s)) :
    (f ⟨sweep D A f t s,hd⟩).val ≠ sweep D A f t s := by
  intro hfixed
  rcases sweep_origin D A f t s with hs | ⟨u,hu,heq⟩
  · have ha := (f ⟨sweep D A f t s,hd⟩).property
    rw [hfixed,hs] at ha
    exact s.property.2 ha
  · have heu : (⟨sweep D A f t s,hd⟩ : {v // D v}) = u :=
      f.injective (Subtype.ext (hfixed.trans heq.symm))
    have heval : (sweep D A f t s).val = u.val.val :=
      congrArg (fun v : {v // D v} => v.val.val) heu
    omega

variable (hforward : ∀ u : {v // D v}, (f u).val ≠ u.val → u.val < (f u).val)

include hforward in
/-- Once a vertex has been processed, a remaining particle there is a
sink, never a vertex carrying an outgoing matching arrow. -/
theorem sweep_processed_not_domain (t : ℕ) (s : Sources D A)
    (hv : (sweep D A f t s).val < t) : ¬D (sweep D A f t s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases heq : (sweep D A f t s).val = t
    · by_cases hd : D (sweep D A f t s)
      · have hf := hforward ⟨sweep D A f t s,hd⟩
          (occupied_not_fixed D A f t s heq hd)
        simp only [sweep,if_pos heq,advance,dif_pos hd] at hv
        change (sweep D A f t s).val < (f ⟨sweep D A f t s,hd⟩).val.val at hf
        omega
      · simpa [sweep,heq,advance,hd] using hd
    · simp only [sweep,if_neg heq] at hv ⊢
      exact ih (by omega)

/-- The particle states remain distinct throughout the sweep. -/
theorem sweep_injective (t : ℕ) : Injective (sweep D A f t) := by
  induction t with
  | zero => exact Subtype.val_injective
  | succ t ih =>
    intro s q heq
    by_cases hs : (sweep D A f t s).val = t <;>
      by_cases hq : (sweep D A f t q).val = t
    · exact ih (Fin.ext (hs.trans hq.symm))
    · simp only [sweep,if_pos hs,if_neg hq] at heq
      by_cases hd : D (sweep D A f t s)
      · rw [advance,dif_pos hd] at heq
        rcases sweep_origin D A f t q with hor | ⟨u,hu,hfu⟩
        · have ha := (f ⟨sweep D A f t s,hd⟩).property
          rw [heq,hor] at ha
          exact False.elim (q.property.2 ha)
        · have hu' : (⟨sweep D A f t s,hd⟩ : {v // D v}) = u :=
            f.injective (Subtype.ext (heq.trans hfu.symm))
          have hh : (sweep D A f t s).val = u.val.val :=
            congrArg (fun v : {v // D v} => v.val.val) hu'
          omega
      · rw [advance,dif_neg hd] at heq
        exact ih heq
    · simp only [sweep,if_neg hs,if_pos hq] at heq
      by_cases hd : D (sweep D A f t q)
      · rw [advance,dif_pos hd] at heq
        rcases sweep_origin D A f t s with hor | ⟨u,hu,hfu⟩
        · have ha := (f ⟨sweep D A f t q,hd⟩).property
          rw [← heq,hor] at ha
          exact False.elim (s.property.2 ha)
        · have hu' : (⟨sweep D A f t q,hd⟩ : {v // D v}) = u :=
            f.injective (Subtype.ext (heq.symm.trans hfu.symm))
          have hh : (sweep D A f t q).val = u.val.val :=
            congrArg (fun v : {v // D v} => v.val.val) hu'
          omega
      · rw [advance,dif_neg hd] at heq
        exact ih heq
    · simp only [sweep,if_neg hs,if_neg hq] at heq
      exact ih heq

include hforward in
theorem sweep_final_sink (s : Sources D A) :
    A (sweep D A f m s) ∧ ¬D (sweep D A f m s) := by
  have hnot := sweep_processed_not_domain D A f hforward m s (sweep D A f m s).isLt
  refine ⟨?_,hnot⟩
  rcases sweep_origin D A f m s with hs | ⟨u,_,hu⟩
  · exact False.elim (hnot (by simpa [hs] using s.property.1))
  · exact hu ▸ (f u).property

def endpoint (s : Sources D A) : Sinks D A :=
  ⟨sweep D A f m s,sweep_final_sink D A f hforward s⟩

theorem endpoint_injective : Injective (endpoint D A f hforward) := by
  intro s t h
  exact sweep_injective D A f m (congrArg Subtype.val h)

include f in
theorem sources_card_eq_sinks_card : Fintype.card (Sources D A) = Fintype.card (Sinks D A) := by
  classical
  have hcard := Fintype.card_congr f
  simp only [Fintype.card_subtype] at hcard
  have hd : Finset.univ.filter (fun v => D v ∧ ¬A v) =
      Finset.univ.filter D \ Finset.univ.filter A := by ext v; simp
  have ha : Finset.univ.filter (fun v => A v ∧ ¬D v) =
      Finset.univ.filter A \ Finset.univ.filter D := by ext v; simp
  change Fintype.card {v : Fin m // D v ∧ ¬A v} = Fintype.card {v : Fin m // A v ∧ ¬D v}
  rw [Fintype.card_subtype,Fintype.card_subtype,hd,ha]
  exact Finset.card_sdiff_comm hcard

/-- Every prescribed sink is reached exactly once. -/
theorem endpoint_bijective : Bijective (endpoint D A f hforward) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨endpoint_injective D A f hforward,sources_card_eq_sinks_card D A f⟩

noncomputable def endpointEquiv : Sources D A ≃ Sinks D A :=
  Equiv.ofBijective (endpoint D A f hforward) (endpoint_bijective D A f hforward)

/-- A particle already at a future vertex waits there until that vertex
is processed. -/
theorem sweep_stays_until (s : Sources D A) (t u : ℕ)
    (htu : t ≤ u) (huv : u ≤ (sweep D A f t s).val) :
    sweep D A f u s = sweep D A f t s := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih =>
    have hi := ih (by omega)
    simp only [sweep,hi]
    rw [if_neg (by omega)]

theorem sweep_source_waits (s : Sources D A) (t : ℕ) (ht : t ≤ s.val.val) :
    sweep D A f t s = s.val := by
  exact sweep_stays_until D A f s 0 t (Nat.zero_le _) ht

include hforward in
/-- Every nonreference matching arrow is actually traversed by one of
the source particles; there are no hidden directed components. -/
theorem nonfixed_vertex_occupied (v : {v // D v}) (hv : (f v).val ≠ v.val) :
    ∃ s : Sources D A, sweep D A f v.val.val s = v.val := by
  have hall : ∀ t, ∀ v : {v // D v}, v.val.val = t → (f v).val ≠ v.val →
      ∃ s : Sources D A, sweep D A f t s = v.val := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro v hvt hnonfixed
      by_cases ha : A v.val
      · let u : {v // D v} := f.symm ⟨v.val,ha⟩
        have hu : (f u).val = v.val := congrArg Subtype.val (f.apply_symm_apply ⟨v.val,ha⟩)
        have hune : (f u).val ≠ u.val := by
          intro heq
          have huv : u = v := Subtype.ext (heq.symm.trans hu)
          exact hnonfixed (huv ▸ hu)
        have hlt := hforward u hune
        rw [hu] at hlt
        have hltval : u.val.val < t := by change u.val.val < v.val.val at hlt; omega
        rcases ih u.val.val hltval u rfl hune with ⟨s,hs⟩
        have hstep : sweep D A f (u.val.val+1) s = v.val := by
          simp only [sweep,hs,↓reduceIte,advance,dif_pos u.property]
          exact hu
        have hwait := sweep_stays_until D A f s (u.val.val+1) t
          (by omega) (by rw [hstep]; omega)
        exact ⟨s,hwait.trans hstep⟩
      · let s : Sources D A := ⟨v.val,v.property,ha⟩
        exact ⟨s,sweep_source_waits D A f s t (by change t ≤ v.val.val; omega)⟩
  exact hall v.val.val v rfl hv

section Score

open scoped BigOperators
variable {K : Type*} [AddCommMonoid K]
variable (w : Fin m → Fin m → K) (hw : ∀ v, w v v = 0)

include hforward hw in
/-- During processing of one vertex, the total path score picks up
precisely that matching arrow's score. -/
theorem sweep_step_score (v : Fin m) :
    (∑ s : Sources D A, w (sweep D A f v.val s) (sweep D A f (v.val+1) s)) =
      if D v then w v (advance D A f v) else 0 := by
  classical
  by_cases hd : D v
  · rw [if_pos hd]
    by_cases hfixed : (f ⟨v,hd⟩).val = v
    · have hstay : ∀ s : Sources D A, sweep D A f (v.val+1) s = sweep D A f v.val s := by
        intro s
        by_cases heq : (sweep D A f v.val s).val = v.val
        · have hs : sweep D A f v.val s = v := Fin.ext heq
          simp only [sweep,hs,↓reduceIte,advance,dif_pos hd,hfixed]
        · simp [sweep,heq]
      simp [hstay,hw,advance,hd,hfixed]
    · rcases nonfixed_vertex_occupied D A f hforward ⟨v,hd⟩ hfixed with ⟨s,hs⟩
      rw [Finset.sum_eq_single s]
      · simp [sweep,hs,advance,hd]
      · intro q _ hqs
        have hne : (sweep D A f v.val q).val ≠ v.val := by
          intro hval
          apply hqs
          apply sweep_injective D A f v.val
          exact (Fin.ext hval).trans hs.symm
        simp [sweep,hne,hw]
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro s _
    by_cases heq : (sweep D A f v.val s).val = v.val
    · have hs : sweep D A f v.val s = v := Fin.ext heq
      simp [sweep,hs,advance,hd,hw]
    · simp [sweep,heq,hw]

include hforward hw in
/-- The forward correspondence preserves the full additive score,
including every nonreference edge exactly once. -/
theorem sweep_score :
    (∑ t : Fin m, ∑ s : Sources D A,
      w (sweep D A f t.val s) (sweep D A f (t.val+1) s)) =
      ∑ v : {v // D v}, w v.val (f v).val := by
  classical
  simp_rw [sweep_step_score D A f hforward w hw]
  have hmask : (∑ v : {v // D v}, w v.val (advance D A f v.val)) =
      ∑ v : Fin m, if D v then w v (advance D A f v) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter D) (by simp)
      (fun v => w v (advance D A f v))]
    exact Finset.sum_filter _ _
  rw [← hmask]
  apply Finset.sum_congr rfl
  intro v _
  simp [advance,v.property]

end Score

end FanIdentity.Full.SweepPaths
