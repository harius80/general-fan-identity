import FanIdentity.Full.PathDeterminants
import FanIdentity.Full.TriangularPaths

/-!
# A finite layered realization of the triangular panel

At reverse time `t`, an active state `a` denotes the literal vertex
`(a,a+t)`. A private waiting lane for source `J` enters the network at
time `J`, at `(0,J)`. The private lanes allow all sources to start at a
common layer without adding any intersections. Every edge after entry
is precisely one of the two triangular-panel arcs.
-/

set_option autoImplicit false

namespace FanIdentity.Full.TriangularNetwork

open Function
open TriangularPaths PathDeterminants
open scoped BigOperators

variable {R : Type*} [CommRing R] [Nontrivial R]

abbrev State (n : ℕ) := Fin (n+1) ⊕ Fin (n+1)

def layer (n : ℕ) (x : ℕ → ℕ → Rˣ) (t : ℕ) : Matrix (State n) (State n) R
  | .inl a, .inl b =>
      if b = a then ↑(x (a.val+1) (a.val+t+2) / x (a.val+1) (a.val+t+1))
      else if b.val = a.val+1 then ↑(x a.val (a.val+t+1) / x (a.val+1) (a.val+t+1))
      else 0
  | .inr J, .inr K => if J = K ∧ J.val < t then 1 else 0
  | .inr J, .inl b => if t = J.val ∧ b = 0 then 1 else 0
  | .inl _, .inr _ => 0

def layers (n : ℕ) (x : ℕ → ℕ → Rˣ) : List (Matrix (State n) (State n) R) :=
  (List.range n).map (layer n x)

def activeHeight {n : ℕ} : State n → ℕ
  | .inl a => a.val
  | .inr _ => 0

theorem layer_from_waiting {n : ℕ} (x : ℕ → ℕ → Rˣ) (t : ℕ)
    (J : Fin (n+1)) (b : State n) (h : layer n x t (.inr J) b ≠ 0) :
    (J.val < t ∧ b = .inr J) ∨ (t = J.val ∧ b = .inl 0) := by
  cases b with
  | inl b =>
    simp only [layer] at h
    split_ifs at h with hc
    · exact Or.inr ⟨hc.1, by rw [hc.2]⟩
    · exact False.elim (h rfl)
  | inr K =>
    simp only [layer] at h
    split_ifs at h with hc
    · exact Or.inl ⟨hc.2, by rw [hc.1]⟩
    · exact False.elim (h rfl)

theorem layer_from_active {n : ℕ} (x : ℕ → ℕ → Rˣ) (t : ℕ)
    (a : Fin (n+1)) (b : State n) (h : layer n x t (.inl a) b ≠ 0) :
    ∃ c, b = .inl c ∧ (c.val = a.val ∨ c.val = a.val+1) := by
  cases b with
  | inl b =>
    refine ⟨b,rfl,?_⟩
    simp only [layer] at h
    split_ifs at h with hc hd
    · exact Or.inl (congrArg Fin.val hc)
    · exact Or.inr hd
    · exact False.elim (h rfl)
  | inr K => exact False.elim (h rfl)

/-- Every nonzero trajectory follows its own private waiting lane up to
its source, enters at height zero, and is active thereafter. -/
theorem trajectory_shape {n : ℕ} (x : ℕ → ℕ → Rˣ) (J : Fin (n+1))
    (hJ : J.val < n) (z : ℕ → State n) (hz : z n = .inr J)
    (hedge : ∀ t, t < n → layer n x t (z (t+1)) (z t) ≠ 0)
    (t : ℕ) (ht : t ≤ n) :
    if J.val < t then z t = .inr J
    else ∃ a, z t = .inl a ∧ (t = J.val → a = 0) := by
  apply Nat.decreasingInduction (motive := fun t _ =>
    if J.val < t then z t = .inr J
    else ∃ a, z t = .inl a ∧ (t = J.val → a = 0)) _ _ ht
  · intro u hu ih
    have he := hedge u hu
    by_cases hprev : J.val < u+1
    · rw [if_pos hprev] at ih
      rw [ih] at he
      rcases layer_from_waiting x u J (z u) he with ⟨hlt,hz⟩ | ⟨heq,hz⟩
      · simp only [if_pos hlt]
        exact hz
      · simp only [heq, lt_self_iff_false, ↓reduceIte]
        exact ⟨0,by simpa [← heq] using hz,fun _ => rfl⟩
    · rw [if_neg hprev] at ih
      rcases ih with ⟨a,ha,_⟩
      rw [ha] at he
      rcases layer_from_active x u a (z u) he with ⟨b,hb,_⟩
      rw [if_neg (by omega)]
      exact ⟨b,hb,by intro heq; omega⟩
  · rw [if_pos hJ]
    exact hz

theorem trajectory_active {n : ℕ} (x : ℕ → ℕ → Rˣ) (J : Fin (n+1))
    (hJ : J.val < n) (z : ℕ → State n) (hz : z n = .inr J)
    (hedge : ∀ t, t < n → layer n x t (z (t+1)) (z t) ≠ 0)
    (t : ℕ) (ht : t ≤ J.val) : ∃ a, z t = .inl a := by
  have h := trajectory_shape x J hJ z hz hedge t (by omega)
  rw [if_neg (by omega)] at h
  exact ⟨h.choose,h.choose_spec.1⟩

theorem trajectory_source {n : ℕ} (x : ℕ → ℕ → Rˣ) (J : Fin (n+1))
    (hJ : J.val < n) (z : ℕ → State n) (hz : z n = .inr J)
    (hedge : ∀ t, t < n → layer n x t (z (t+1)) (z t) ≠ 0) :
    z J.val = .inl 0 := by
  have h := trajectory_shape x J hJ z hz hedge J.val (by omega)
  rw [if_neg (lt_irrefl _)] at h
  rcases h with ⟨a,ha,ha₀⟩
  simpa [ha₀ rfl] using ha

/-- Recover the literal triangular path from a nonzero layered trajectory. -/
def trajectoryPath {n : ℕ} (x : ℕ → ℕ → Rˣ) (J : Fin (n+1))
    (hJ : J.val < n) (z : ℕ → State n) (hz : z n = .inr J)
    (hedge : ∀ t, t < n → layer n x t (z (t+1)) (z t) ≠ 0) : Path J.val where
  height t := if t ≤ J.val then activeHeight (z t) else 0
  zero_beyond := by
    intro t ht
    by_cases heq : t = J.val
    · subst t
      simp [trajectory_source x J hJ z hz hedge,activeHeight]
    · simp [show ¬t ≤ J.val by omega]
  step := by
    intro t
    by_cases ht : t < J.val
    · have htle : t ≤ J.val := by omega
      have hts : t+1 ≤ J.val := by omega
      simp only [if_pos htle,if_pos hts]
      rcases trajectory_active x J hJ z hz hedge (t+1) hts with ⟨a,ha⟩
      have he := hedge t (by omega)
      rw [ha] at he
      rcases layer_from_active x t a (z t) he with ⟨b,hb,hcases⟩
      simp only [ha,hb,activeHeight]
      rcases hcases with h | h <;> omega
    · have hts : ¬t+1 ≤ J.val := by omega
      simp only [if_neg hts]
      by_cases heq : t = J.val
      · subst t
        simp [trajectory_source x J hJ z hz hedge,activeHeight]
      · simp [show ¬t ≤ J.val by omega]

theorem trajectoryPath_height {n : ℕ} (x : ℕ → ℕ → Rˣ) (J : Fin (n+1))
    (hJ : J.val < n) (z : ℕ → State n) (hz : z n = .inr J)
    (hedge : ∀ t, t < n → layer n x t (z (t+1)) (z t) ≠ 0)
    (t : ℕ) (ht : t ≤ J.val) :
    (trajectoryPath x J hJ z hz hedge).height t = activeHeight (z t) := by
  simp [trajectoryPath,ht]

def sourcePort {n : ℕ} (j : Fin n) : State n := .inr j.castSucc
def sinkPort {n : ℕ} (i : Fin n) : State n := .inl i.castSucc

theorem sourcePort_injective (n : ℕ) : Injective (@sourcePort n) := by
  intro i j h
  exact Fin.ext (congrArg (fun s => match s with
    | Sum.inl a => a.val | Sum.inr a => a.val) h)

theorem sinkPort_injective (n : ℕ) : Injective (@sinkPort n) := by
  intro i j h
  exact Fin.ext (congrArg (fun s => match s with
    | Sum.inl a => a.val | Sum.inr a => a.val) h)

def fallback {ι : Type*} {n : ℕ} : ι → State n := fun _ => .inr 0

theorem layers_length (n : ℕ) (x : ℕ → ℕ → Rˣ) : (layers n x).length = n := by
  simp [layers]

theorem layers_get (n : ℕ) (x : ℕ → ℕ → Rˣ) (t : ℕ) (ht : t < n) :
    ((layers n x)[t]?).getD 0 = layer n x t := by
  simp [layers,List.getElem?_eq_getElem,ht]

section History

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable (x : ℕ → ℕ → Rˣ) (J I : ι → Fin n)
variable (trace : List (ι → State n))
variable (htrace : trace ∈ histories (layers n x) (sourcePort ∘ J) (sinkPort ∘ I))
variable (hw : historyWeight (layers n x) trace ≠ 0)

include htrace in
theorem history_source (i : ι) :
    stateAt trace fallback n i = .inr (J i).castSucc := by
  have h := congrFun (stateAt_last (layers n x) (sourcePort ∘ J) (sinkPort ∘ I)
    fallback trace htrace) i
  simpa [layers_length,sourcePort] using h

include htrace hw in
theorem history_edge (t : ℕ) (ht : t < n) (i : ι) :
    layer n x t (stateAt trace fallback (t+1) i) (stateAt trace fallback t i) ≠ 0 := by
  have h := historyWeight_nonzero_step (layers n x) (sourcePort ∘ J) (sinkPort ∘ I)
    fallback trace htrace hw t (by simpa [layers_length] using ht) i
  simpa [layers_get n x t ht] using h

def historyPath (i : ι) : Path (J i).val :=
  trajectoryPath x (J i).castSucc (J i).isLt (fun t => stateAt trace fallback t i)
    (history_source x J I trace htrace i) (fun t ht => history_edge x J I trace htrace hw t ht i)

theorem historyPath_sink (i : ι) : (historyPath x J I trace htrace hw i).sink = (I i).val := by
  have hh := congrFun (stateAt_head (layers n x) (sourcePort ∘ J) (sinkPort ∘ I)
    fallback trace htrace) i
  simp only [historyPath,Path.sink,trajectoryPath,Nat.zero_le,↓reduceIte]
  rw [hh]
  rfl

theorem historyPath_disjoint (hJ : Injective J) (hI : Injective I) (i j : ι) (hij : i ≠ j) :
    (historyPath x J I trace htrace hw i).Disjoint
      (historyPath x J I trace htrace hw j) := by
  intro t hti htj heq
  have hinj := stateAt_injective (layers n x) (sourcePort ∘ J) (sinkPort ∘ I)
    fallback ((sourcePort_injective n).comp hJ) ((sinkPort_injective n).comp hI)
    trace htrace t (by rw [layers_length]; have hi := (J i).isLt; omega)
  rcases trajectory_active x (J i).castSucc (J i).isLt
    (fun u => stateAt trace fallback u i) (history_source x J I trace htrace i)
    (fun u hu => history_edge x J I trace htrace hw u hu i) t hti with ⟨a,ha⟩
  rcases trajectory_active x (J j).castSucc (J j).isLt
    (fun u => stateAt trace fallback u j) (history_source x J I trace htrace j)
    (fun u hu => history_edge x J I trace htrace hw u hu j) t htj with ⟨b,hb⟩
  simp only [historyPath,trajectoryPath,Fin.val_castSucc,if_pos hti,if_pos htj,ha,hb,activeHeight] at heq
  have hab : a = b := Fin.ext heq
  apply hij
  apply hinj
  rw [ha,hb,hab]

end History

def consecutiveSources {n r : ℕ} (d : ℕ) (h : d+r ≤ n) (i : Fin r) : Fin n :=
  ⟨d+i.val,by have := i.isLt; omega⟩

def firstSinks {n r : ℕ} (h : r ≤ n) (i : Fin r) : Fin n :=
  ⟨i.val,by have := i.isLt; omega⟩

theorem consecutiveSources_injective {n r : ℕ} (d : ℕ) (h : d+r ≤ n) :
    Injective (consecutiveSources d h) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  apply Fin.ext
  simp only [consecutiveSources] at hv
  omega

theorem firstSinks_injective {n r : ℕ} (h : r ≤ n) :
    Injective (firstSinks h) := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun a : Fin n => a.val) hij

/-- In a chamber minor every nonzero concrete history has the identity
endpoint permutation. This proves positivity of the determinant sign
from the geometry, without a sign assumption. -/
theorem chamber_history_permutation {n r : ℕ} (x : ℕ → ℕ → Rˣ)
    (d : ℕ) (h : d+r ≤ n) (σ : Equiv.Perm (Fin r))
    (trace : List (Fin r → State n))
    (htrace : trace ∈ histories (layers n x)
      (sourcePort ∘ consecutiveSources d h ∘ σ)
      (sinkPort ∘ firstSinks (by omega : r ≤ n)))
    (hw : historyWeight (layers n x) trace ≠ 0) : σ = Equiv.refl _ := by
  let J := consecutiveSources d h ∘ σ
  let I := firstSinks (by omega : r ≤ n)
  let p := historyPath x J I trace htrace hw
  have hJ : Injective J := (consecutiveSources_injective d h).comp σ.injective
  have hI : Injective I := firstSinks_injective _
  have hmono : StrictMono σ := by
    intro i j hij
    by_contra hn
    have hne : σ i ≠ σ j := fun heq => (ne_of_lt hij) (σ.injective heq)
    have hrev : σ j < σ i := by omega
    have hd := historyPath_disjoint x J I trace htrace hw hJ hI j i (ne_of_gt hij)
    have hord := (p j).disjoint_sink_order (p i) (by
      simp only [J,Function.comp_apply,consecutiveSources]; exact Nat.add_lt_add_left hrev d) hd
    simp only [p,historyPath_sink,I,firstSinks] at hord
    omega
  apply Equiv.ext
  intro i
  have hmonoi : StrictMono σ.symm := by
    intro a b hab
    apply hmono.lt_iff_lt.mp
    simpa using hab
  have hi := hmonoi.le_apply (x := σ i)
  exact le_antisymm (by simpa using hi) hmono.le_apply

/-- Place an actual triangular path in the common-layer network, using
its private source lane before entry. -/
def paddedPathState {n J : ℕ} (p : Path J) (hJ : J < n) (t : ℕ) : State n :=
  if J < t then .inr ⟨J,by omega⟩
  else .inl ⟨p.height t,by have := p.height_le_remaining t; omega⟩

theorem paddedPathState_initial {n J : ℕ} (p : Path J) (hJ : J < n) :
    paddedPathState p hJ n = sourcePort ⟨J,hJ⟩ := by
  simp [paddedPathState,hJ,sourcePort]

theorem paddedPathState_final {n J : ℕ} (p : Path J) (hJ : J < n)
    (i : Fin n) (hi : p.sink = i.val) :
    paddedPathState p hJ 0 = sinkPort i := by
  simp only [paddedPathState,Nat.not_lt_zero,↓reduceIte,sinkPort]
  congr 1
  apply Fin.ext
  exact hi

theorem paddedPath_layer_weight {n J : ℕ} (x : ℕ → ℕ → Rˣ)
    (p : Path J) (hJ : J < n) (t : ℕ) :
    layer n x t (paddedPathState p hJ (t+1)) (paddedPathState p hJ t) =
      if t < J then ↑(p.arcWeight x t) else 1 := by
  by_cases ht : t < J
  · have ht₀ : ¬J < t := by omega
    have ht₁ : ¬J < t+1 := by omega
    simp only [if_pos ht,paddedPathState,if_neg ht₀,if_neg ht₁,layer,Path.arcWeight]
    have hfin : (⟨p.height t,by have := p.height_le_remaining t; omega⟩ : Fin (n+1)) =
        ⟨p.height (t+1),by have := p.height_le_remaining (t+1); omega⟩ ↔
        p.height t = p.height (t+1) := Fin.ext_iff
    simp only [hfin]
    rcases p.edge_cases t with heq | heq
    · simp only [heq,↓reduceIte]
    · have hne : p.height t ≠ p.height (t+1) := by omega
      simp only [if_neg hne,Fin.val_mk,if_pos heq]
  · by_cases heq : t = J
    · subst t
      simp [paddedPathState,layer,p.source,ht]
    · have hlt : J < t := by omega
      have hlt₁ : J < t+1 := by omega
      simp [paddedPathState,layer,hlt,hlt₁,ht]

theorem paddedPath_weight {n J : ℕ} (x : ℕ → ℕ → Rˣ)
    (p : Path J) (hJ : J < n) :
    (∏ t ∈ Finset.range n,
      layer n x t (paddedPathState p hJ (t+1)) (paddedPathState p hJ t)) =
      ↑(p.weight x) := by
  simp_rw [paddedPath_layer_weight]
  have hprod : (∏ t ∈ Finset.range n, if t < J then (↑(p.arcWeight x t) : R) else 1) =
      ∏ t ∈ Finset.range J, (↑(p.arcWeight x t) : R) := by
    rw [← Finset.prod_subset (Finset.range_mono (Nat.le_of_lt hJ))]
    · apply Finset.prod_congr rfl
      intro t ht
      rw [if_pos (Finset.mem_range.mp ht)]
    · intro t _ ht
      exact if_neg (by simpa using ht)
  rw [hprod]
  simp [Path.weight]

theorem paddedPathState_ne {n J K : ℕ} (p : Path J) (q : Path K)
    (hJ : J < n) (hK : K < n) (hJK : J ≠ K) (hd : p.Disjoint q) (t : ℕ) :
    paddedPathState p hJ t ≠ paddedPathState q hK t := by
  intro heq
  by_cases hp : J < t <;> by_cases hq : K < t
  · simp only [paddedPathState,if_pos hp,if_pos hq,Sum.inr.injEq,Fin.mk.injEq] at heq
    exact hJK heq
  · simp [paddedPathState,hp,hq] at heq
  · simp [paddedPathState,hp,hq] at heq
  · simp only [paddedPathState,if_neg hp,if_neg hq,Sum.inl.injEq,Fin.mk.injEq] at heq
    exact hd t (by omega) (by omega) heq

def chamberStates {n r : ℕ} (d : ℕ) (h : d+r ≤ n) (t : ℕ) (i : Fin r) : State n :=
  paddedPathState (chamberPath d i.val) (by have := i.isLt; omega) t

theorem chamberStates_injective {n r : ℕ} (d : ℕ) (h : d+r ≤ n) (t : ℕ) :
    Injective (chamberStates d h t) := by
  intro i j heq
  by_contra hne
  have hval : i.val ≠ j.val := fun hval => hne (Fin.ext hval)
  have hdis : (chamberPath d i.val).Disjoint (chamberPath d j.val) := by
    rcases lt_or_gt_of_ne hval with hij | hji
    · exact chamberPaths_disjoint d i.val j.val hij
    · intro u hui huj heq
      exact chamberPaths_disjoint d j.val i.val hji u huj hui heq.symm
  exact paddedPathState_ne _ _ _ _ (by omega) hdis t heq

theorem chamberStates_initial {n r : ℕ} (d : ℕ) (h : d+r ≤ n) :
    chamberStates d h n = sourcePort ∘ consecutiveSources d h := by
  funext i
  exact paddedPathState_initial (chamberPath d i.val) _

theorem chamberStates_final {n r : ℕ} (d : ℕ) (h : d+r ≤ n) :
    chamberStates d h 0 = sinkPort ∘ firstSinks (by omega : r ≤ n) := by
  funext i
  exact paddedPathState_final (chamberPath d i.val) _ _ (chamberPath_sink d i.val)

def chamberTrace {n r : ℕ} (d : ℕ) (h : d+r ≤ n) : List (Fin r → State n) :=
  traceOfStates n (chamberStates d h)

theorem chamberTrace_mem {n r : ℕ} (x : ℕ → ℕ → Rˣ) (d : ℕ) (h : d+r ≤ n) :
    chamberTrace d h ∈ histories (layers n x)
      (sourcePort ∘ consecutiveSources d h) (sinkPort ∘ firstSinks (by omega : r ≤ n)) := by
  have hm := traceOfStates_mem (layers n x) (chamberStates d h)
    (fun u _ => chamberStates_injective d h u)
  simpa [layers_length,chamberStates_initial,chamberStates_final,chamberTrace] using hm

theorem chamberTrace_weight {n r : ℕ} (x : ℕ → ℕ → Rˣ) (d : ℕ) (h : d+r ≤ n) :
    historyWeight (layers n x) (chamberTrace d h) =
      ∏ i : Fin r, (↑((chamberPath d i.val).weight x) : R) := by
  have hw := historyWeight_traceOfStates (layers n x) (chamberStates d h)
  simp only [layers_length] at hw
  rw [show chamberTrace d h = traceOfStates (layers n x).length (chamberStates d h)
    by rw [layers_length]; rfl,historyWeight_traceOfStates]
  simp only [layers_length,stepWeight]
  have hget : ∀ t ∈ Finset.range n, ((layers n x)[t]?).getD 0 = layer n x t :=
    fun t ht => layers_get n x t (Finset.mem_range.mp ht)
  simp_rw [Finset.prod_congr rfl (fun t ht => congrArg
    (fun A => ∏ i : Fin r, A (chamberStates d h (t+1) i) (chamberStates d h t i))
    (hget t ht))]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  exact paddedPath_weight x (chamberPath d i.val) _

theorem trajectory_eq_paddedPathState {n : ℕ} (x : ℕ → ℕ → Rˣ)
    (J : Fin (n+1)) (hJ : J.val < n) (z : ℕ → State n)
    (hz : z n = .inr J)
    (hedge : ∀ t, t < n → layer n x t (z (t+1)) (z t) ≠ 0)
    (t : ℕ) (ht : t ≤ n) :
    z t = paddedPathState (trajectoryPath x J hJ z hz hedge) hJ t := by
  have hshape := trajectory_shape x J hJ z hz hedge t ht
  by_cases hlt : J.val < t
  · rw [if_pos hlt] at hshape
    simpa [paddedPathState,hlt] using hshape
  · rw [if_neg hlt] at hshape
    rcases hshape with ⟨a,ha,_⟩
    simp only [paddedPathState,if_neg hlt]
    rw [ha]
    congr 1
    apply Fin.ext
    simp [trajectoryPath,show t ≤ J.val by omega,ha,activeHeight]

/-- Among all concrete histories for the chamber, only the forced one
can carry nonzero weight. -/
theorem chamber_history_unique {n r : ℕ} (x : ℕ → ℕ → Rˣ)
    (d : ℕ) (h : d+r ≤ n) (trace : List (Fin r → State n))
    (htrace : trace ∈ histories (layers n x)
      (sourcePort ∘ consecutiveSources d h) (sinkPort ∘ firstSinks (by omega : r ≤ n)))
    (hw : historyWeight (layers n x) trace ≠ 0) : trace = chamberTrace d h := by
  let J := consecutiveSources d h
  let I := firstSinks (by omega : r ≤ n)
  let p := historyPath x J I trace htrace hw
  have hp : ∀ i, p i = chamberPath d i.val := by
    apply chamber_family_unique p
    · intro i
      exact historyPath_sink x J I trace htrace hw i
    · intro i j hij
      exact historyPath_disjoint x J I trace htrace hw
        (consecutiveSources_injective d h) (firstSinks_injective _)
        i j (ne_of_lt hij)
  have hlen := histories_length (layers n x) (sourcePort ∘ J) (sinkPort ∘ I) trace htrace
  simp only [layers_length] at hlen
  apply list_eq_of_stateAt_eq trace (chamberTrace d h) fallback
  · simpa [chamberTrace,traceOfStates_length] using hlen
  · intro t ht
    have htn : t ≤ n := by omega
    rw [show chamberTrace d h = traceOfStates n (chamberStates d h) from rfl,
      stateAt_traceOfStates n (chamberStates d h) fallback t htn]
    funext i
    have htj := trajectory_eq_paddedPathState x (J i).castSucc (J i).isLt
      (fun u => stateAt trace fallback u i)
      (history_source x J I trace htrace i)
      (fun u hu => history_edge x J I trace htrace hw u hu i) t htn
    change stateAt trace fallback t i = paddedPathState (p i) (J i).isLt t at htj
    rw [hp i] at htj
    exact htj

theorem chamber_history_sum {n r : ℕ} (x : ℕ → ℕ → Rˣ) (d : ℕ) (h : d+r ≤ n) :
    ((histories (layers n x) (sourcePort ∘ consecutiveSources d h)
      (sinkPort ∘ firstSinks (by omega : r ≤ n))).map
        (historyWeight (layers n x))).sum =
      ∏ i : Fin r, (↑((chamberPath d i.val).weight x) : R) := by
  classical
  rw [← List.sum_toFinset _ (histories_nodup _ _ _)]
  rw [Finset.sum_eq_single (chamberTrace d h)]
  · exact chamberTrace_weight x d h
  · intro tr htr hne
    by_contra hw
    exact hne (chamber_history_unique x d h tr (List.mem_toFinset.mp htr) hw)
  · intro hn
    exact False.elim (hn (List.mem_toFinset.mpr (chamberTrace_mem x d h)))

theorem nonidentity_chamber_history_sum {n r : ℕ} (x : ℕ → ℕ → Rˣ)
    (d : ℕ) (h : d+r ≤ n) (σ : Equiv.Perm (Fin r)) (hσ : σ ≠ Equiv.refl _) :
    ((histories (layers n x) (sourcePort ∘ consecutiveSources d h ∘ σ)
      (sinkPort ∘ firstSinks (by omega : r ≤ n))).map
        (historyWeight (layers n x))).sum = 0 := by
  classical
  rw [← List.sum_toFinset _ (histories_nodup _ _ _)]
  apply Finset.sum_eq_zero
  intro tr htr
  by_contra hw
  exact hσ (chamber_history_permutation x d h σ tr (List.mem_toFinset.mp htr) hw)

/-- The actual transfer minor is the weight of the unique triangular
chamber family. All other endpoint permutations and all intersecting
families have been eliminated by proved cancellation and path geometry. -/
theorem transfer_chamber_minor {n r : ℕ} (x : ℕ → ℕ → Rˣ) (d : ℕ) (h : d+r ≤ n) :
    ((transfer (layers n x)).submatrix (sourcePort ∘ consecutiveSources d h)
      (sinkPort ∘ firstSinks (by omega : r ≤ n))).det =
      ∏ i : Fin r, (↑((chamberPath d i.val).weight x) : R) := by
  classical
  rw [det_transfer_eq_signed_histories,Finset.sum_eq_single (Equiv.refl _)]
  · simpa using chamber_history_sum x d h
  · intro σ _ hσ
    simp only [Function.comp_assoc]
    rw [nonidentity_chamber_history_sum x d h σ hσ,mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

/-- The panel matrix has sinks as rows and sources as columns, exactly as
in the paper. -/
def panelMatrix (n : ℕ) (x : ℕ → ℕ → Rˣ) : Matrix (Fin n) (Fin n) R :=
  ((transfer (layers n x)).submatrix sourcePort sinkPort).transpose

theorem panel_chamber_minor {n r : ℕ} (x : ℕ → ℕ → Rˣ) (d : ℕ) (h : d+r ≤ n) :
    ((panelMatrix n x).submatrix (firstSinks (by omega : r ≤ n))
      (consecutiveSources d h)).det =
      ∏ i : Fin r, (↑((chamberPath d i.val).weight x) : R) := by
  have hm : (panelMatrix n x).submatrix (firstSinks (by omega : r ≤ n))
      (consecutiveSources d h) =
      (((transfer (layers n x)).submatrix (sourcePort ∘ consecutiveSources d h)
        (sinkPort ∘ firstSinks (by omega : r ≤ n)))).transpose := by
    rfl
  rw [hm,Matrix.det_transpose,transfer_chamber_minor]

theorem panelMatrix_upperTriangular (n : ℕ) (x : ℕ → ℕ → Rˣ)
    (i j : Fin n) (hij : j < i) : panelMatrix n x i j = 0 := by
  classical
  let J : Fin 1 → Fin n := fun _ => j
  let I : Fin 1 → Fin n := fun _ => i
  have he := det_transfer_eq_signed_histories (layers n x) (sourcePort ∘ J) (sinkPort ∘ I)
  have he' : panelMatrix n x i j =
      ((histories (layers n x) (sourcePort ∘ J) (sinkPort ∘ I)).map
        (historyWeight (layers n x))).sum := by
    simpa [Matrix.det_fin_one,panelMatrix,J,I,Function.comp_def] using he
  rw [he',← List.sum_toFinset _ (histories_nodup _ _ _)]
  apply Finset.sum_eq_zero
  intro tr htr
  by_contra hw
  have hmem := List.mem_toFinset.mp htr
  let p := historyPath x J I tr hmem hw (0 : Fin 1)
  have hbound := p.height_le_remaining 0
  have hsink := historyPath_sink x J I tr hmem hw (0 : Fin 1)
  change p.height 0 = i.val at hsink
  change p.height 0 ≤ j.val-0 at hbound
  rw [hsink] at hbound
  omega

/-- The precise diagonal gauge used in the paper, written in units so
that every division is certified to be by a nonzero variable. -/
def normalizedPanel (n : ℕ) (x : ℕ → ℕ → Rˣ) : Matrix (Fin n) (Fin n) R :=
  fun i j => ↑(x (i.val+1) (i.val+1) / x 0 (j.val+1)) * panelMatrix n x i j

theorem normalizedPanel_upperTriangular (n : ℕ) (x : ℕ → ℕ → Rˣ)
    (i j : Fin n) (hij : j < i) : normalizedPanel n x i j = 0 := by
  simp [normalizedPanel,panelMatrix_upperTriangular n x i j hij]

/-- All consecutive flag minors of the concrete normalized panel matrix.
This is the chamber Ansatz conclusion derived from actual paths. -/
theorem normalizedPanel_chamber_minor {n r : ℕ} (x : ℕ → ℕ → Rˣ)
    (d : ℕ) (h : d+r ≤ n) :
    ((normalizedPanel n x).submatrix (firstSinks (by omega : r ≤ n))
      (consecutiveSources d h)).det = ↑(x r (d+r) / x 0 (d+r)) := by
  classical
  let A := (panelMatrix n x).submatrix (firstSinks (by omega : r ≤ n))
    (consecutiveSources d h)
  let b : Fin r → R := fun i => ↑(x (i.val+1) (i.val+1))
  let c : Fin r → R := fun j => ↑((x 0 (d+j.val+1))⁻¹)
  have hg : (normalizedPanel n x).submatrix (firstSinks (by omega : r ≤ n))
      (consecutiveSources d h) = Matrix.of (fun i j => b i * (c j * A i j)) := by
    ext i j
    simp [normalizedPanel,A,b,c,Matrix.submatrix_apply,firstSinks,consecutiveSources,
      div_eq_mul_inv,mul_assoc]
  rw [hg,Matrix.det_mul_column]
  change (∏ i,b i) * (Matrix.of (fun i j => c j * A i j)).det = _
  rw [Matrix.det_mul_row]
  change (∏ i, b i) * ((∏ i,c i) * A.det) = _
  rw [show A.det = ∏ i : Fin r, (↑((chamberPath d i.val).weight x) : R)
    from panel_chamber_minor x d h]
  have hc : (∏ i : Fin r, b i) *
      ((∏ i : Fin r,c i) * ∏ i : Fin r, (↑((chamberPath d i.val).weight x) : R)) =
      ↑(∏ l ∈ Finset.range r,
        (x (l+1) (l+1) / x 0 (d+l+1)) * (chamberPath d l).weight x) := by
    simp [b,c,div_eq_mul_inv,Finset.prod_mul_distrib,← Fin.prod_univ_eq_prod_range,mul_assoc]
    have hinv : (∏ i : Fin r, (↑((x 0 (d+i.val+1))⁻¹) : R)) =
        ↑((∏ i : Fin r, x 0 (d+i.val+1))⁻¹) := by
      rw [← Finset.prod_inv_distrib]
      exact (map_prod (Units.coeHom R) (fun i : Fin r => (x 0 (d+i.val+1))⁻¹) Finset.univ).symm
    rw [hinv]
  rw [hc,normalized_chamber_family_weight]

/-- Multiplicative form convenient for frame induction and seed
identification: the source-boundary value clears the denominator. -/
theorem normalizedPanel_chamber_cleared {n r : ℕ} (x : ℕ → ℕ → Rˣ)
    (d : ℕ) (h : d+r ≤ n) :
    (↑(x 0 (d+r)) : R) *
      ((normalizedPanel n x).submatrix (firstSinks (by omega : r ≤ n))
        (consecutiveSources d h)).det = ↑(x r (d+r)) := by
  rw [normalizedPanel_chamber_minor]
  rw [← Units.val_mul]
  congr 1
  exact mul_div_cancel _ _

end FanIdentity.Full.TriangularNetwork
