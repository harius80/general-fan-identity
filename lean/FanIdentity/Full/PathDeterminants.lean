import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Layered path determinants by intermediate-vertex cancellation

This module proves the determinant expansion used for a finite layered
weighted network.  A layer is a finite square transition matrix; a zero
entry can encode a missing arc.  Path labels form a second finite type.

The rectangular multiplication lemma explicitly discards noninjective
intermediate vertex maps: their two equal columns have zero determinant.
The underlying determinant theorem proves this by transposition/sign
cancellation.  Iteration yields the signed partition function of families
whose intermediate vertex maps are injective.  No path-determinant identity
is an assumption of any theorem below.

Layer lists are stored in reverse chronological order: `A :: layers`
means that `A` is the final layer.  This convention makes the last-layer
decomposition of an actual path family coincide with the recursive formula.
-/

set_option autoImplicit false

namespace FanIdentity.Full.PathDeterminants

open scoped BigOperators
open Equiv Equiv.Perm Finset Function

variable {ι V R : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [CommRing R]

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : R)

/-- Multilinearity of the determinant for a rectangular matrix product,
before cancellation of repeated intermediate vertices. -/
theorem det_rectangular_mul_all (A : Matrix ι V R) (B : Matrix V ι R) :
    (A * B).det =
      ∑ f : ι → V, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  calc
    (A * B).det =
        ∑ f : ι → V, ∑ σ : Perm ι,
          ε σ * ∏ i, A (σ i) (f i) * B (f i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum,
        mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = ∑ f : ι → V, (A.submatrix id f).det * ∏ i, B (f i) i := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq,
        Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]

/-- A repeated intermediate vertex gives equal columns and hence contributes zero. -/
theorem noninjective_intermediate_det_zero (A : Matrix ι V R) (f : ι → V)
    (hf : ¬ Injective f) : (A.submatrix id f).det = 0 := by
  classical
  have hw : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra hn
    apply hf
    intro i j hij
    by_contra hne
    exact hn ⟨i, j, hij, hne⟩
  rcases hw with ⟨i, j, hij, hne⟩
  apply Matrix.det_zero_of_column_eq hne
  intro r
  simp only [Matrix.submatrix_apply, hij]

/-- Explicit sign-reversing endpoint-transposition cancellation at a collision.
The fixed intermediate map has two equal values; swapping the two endpoint
labels preserves the edge product, reverses the sign, has no fixed point,
and is an involution. -/
theorem collision_transposition_cancellation (A : Matrix ι V R) (B : Matrix V ι R)
    (f : ι → V) (i j : ι) (hij : i ≠ j) (hfij : f i = f j) :
    (∑ σ : Perm ι, ε σ * ∏ x, A (σ x) (f x) * B (f x) x) = 0 := by
  classical
  exact Finset.sum_involution (fun σ _ => σ * Equiv.swap i j)
    (fun σ _ => by
      have hw : (∏ x, A (σ x) (f x)) =
          ∏ x, A ((σ * Equiv.swap i j) x) (f x) :=
        Fintype.prod_equiv (Equiv.swap i j) _ _ (by simp [apply_swap_eq_self hfij])
      simp [hw, sign_swap hij, -sign_swap', prod_mul_distrib])
    (fun σ _ _ => (not_congr mul_swap_eq_iff).mpr hij)
    (fun _ _ => mem_univ _) (fun σ _ => mul_swap_involutive i j σ)

/-- Rectangular Cauchy--Binet in the form needed for one-layer path extension.
Only injective intermediate vertex assignments remain. -/
theorem det_rectangular_mul_injective (A : Matrix ι V R) (B : Matrix V ι R) :
    (A * B).det =
      ∑ f : ι → V with Injective f,
        (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  rw [det_rectangular_mul_all]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro f _ hf
  have hnot : ¬ Injective f := by simpa only [mem_filter, mem_univ, true_and] using hf
  rw [noninjective_intermediate_det_zero A f hnot, zero_mul]

/-- The full one-particle transfer matrix, with the final layer listed first. -/
def transfer : List (Matrix V V R) → Matrix V V R
  | [] => 1
  | A :: layers => transfer layers * A

/-- One layer of a labelled path family: multiply the individual edge weights. -/
def stepWeight (A : Matrix V V R) (s t : ι → V) : R :=
  ∏ i, A (s i) (t i)

/-- The weight sum of labelled families, with no shared intermediate vertex.

The empty family exists precisely when its start and finish maps agree.
At each additional layer the sum is over an injective map of path labels to
the intermediate vertices, followed by the actual final-layer edge product.
Thus this is a direct path-family recursion, independent of determinants.
If the supplied start/finish maps are injective, the endpoints are disjoint
as well. -/
noncomputable def disjointWeight : List (Matrix V V R) → (ι → V) → (ι → V) → R
  | [], s, t => if s = t then 1 else 0
  | A :: layers, s, t =>
      ∑ f : ι → V with Injective f,
        disjointWeight layers s f * stepWeight A f t

/-- The endpoint permutation and its determinant sign are explicit. -/
noncomputable def signedDisjointWeight (layers : List (Matrix V V R))
    (s t : ι → V) : R :=
  ∑ σ : Perm ι, ε σ * disjointWeight layers (s ∘ σ) t

theorem prod_kronecker (s t : ι → V) :
    (∏ i, if s i = t i then (1 : R) else 0) = if s = t then 1 else 0 := by
  classical
  by_cases h : s = t
  · subst t
    simp
  · have hw : ∃ i, s i ≠ t i := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    rcases hw with ⟨i, hi⟩
    rw [if_neg h]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

/-- The signed disjoint-family partition function equals the corresponding
minor of the transfer matrix.  Intersections are eliminated layer by layer
using the proved rectangular cancellation lemma. -/
theorem det_transfer_eq_signed_disjointWeight
    (layers : List (Matrix V V R)) (s t : ι → V) :
    ((transfer layers).submatrix s t).det = signedDisjointWeight layers s t := by
  classical
  induction layers generalizing s t with
  | nil =>
      simp only [transfer, signedDisjointWeight, disjointWeight,
        Matrix.det_apply', Matrix.submatrix_apply, Matrix.one_apply]
      apply Finset.sum_congr rfl
      intro σ _
      rw [show (∏ i, if s (σ i) = t i then (1 : R) else 0) =
        if s ∘ σ = t then 1 else 0 from prod_kronecker (s ∘ σ) t]
  | cons A layers ih =>
      have hm : (transfer (A :: layers)).submatrix s t =
          (transfer layers).submatrix s id * A.submatrix id t := by
        ext i j
        simp only [transfer, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
      rw [hm, det_rectangular_mul_injective]
      simp only [Matrix.submatrix_submatrix, Function.comp_def, id_eq,
        Matrix.submatrix_apply]
      simp_rw [ih]
      simp only [signedDisjointWeight, disjointWeight, stepWeight]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]

/-! ## Concrete state histories

A history lists the vertex occupied by each path label at each layer.  Its
order is final-to-initial, matching the layer-list convention.  The
enumerator below builds these actual lists independently of determinants.
-/

/-- Enumerate the concrete histories with injective intermediate states. -/
noncomputable def histories : List (Matrix V V R) → (ι → V) → (ι → V) →
    List (List (ι → V))
  | [], s, t => if s = t then [[s]] else []
  | _A :: layers, s, t =>
      ((univ : Finset (ι → V)).filter Injective).toList.flatMap fun f =>
        (histories layers s f).map (List.cons t)

/-- Product of every actual transition weight along a concrete history. -/
noncomputable def historyWeight : List (Matrix V V R) → List (ι → V) → R
  | [], [_] => 1
  | [], _ => 0
  | A :: layers, t :: s :: rest =>
      historyWeight layers (s :: rest) * stepWeight A s t
  | _ :: _, _ => 0

theorem histories_head (layers : List (Matrix V V R)) (s t : ι → V)
    (trace : List (ι → V)) (htrace : trace ∈ histories layers s t) :
    ∃ rest, trace = t :: rest := by
  classical
  cases layers with
  | nil =>
      by_cases h : s = t
      · subst t
        simp [histories] at htrace
        subst trace
        exact ⟨[], rfl⟩
      · simp [histories, h] at htrace
  | cons A layers =>
      simp only [histories] at htrace
      rcases List.mem_flatMap.mp htrace with ⟨f, _, htrace⟩
      rcases List.mem_map.mp htrace with ⟨rest, _, heq⟩
      exact ⟨rest, heq.symm⟩

theorem histories_length (layers : List (Matrix V V R)) (s t : ι → V)
    (trace : List (ι → V)) (htrace : trace ∈ histories layers s t) :
    trace.length = layers.length + 1 := by
  classical
  induction layers generalizing s t trace with
  | nil =>
      by_cases h : s = t
      · subst t
        simp [histories] at htrace
        subst trace
        rfl
      · simp [histories, h] at htrace
  | cons A layers ih =>
      simp only [histories] at htrace
      rcases List.mem_flatMap.mp htrace with ⟨f, _, htrace⟩
      rcases List.mem_map.mp htrace with ⟨rest, hrest, heq⟩
      subst trace
      simp only [List.length_cons, ih s f rest hrest]

theorem histories_last (layers : List (Matrix V V R)) (s t : ι → V)
    (trace : List (ι → V)) (htrace : trace ∈ histories layers s t) :
    trace.getLast? = some s := by
  classical
  induction layers generalizing s t trace with
  | nil =>
      by_cases h : s = t
      · subst t
        simp [histories] at htrace
        subst trace
        rfl
      · simp [histories, h] at htrace
  | cons A layers ih =>
      simp only [histories] at htrace
      rcases List.mem_flatMap.mp htrace with ⟨f, _, htrace⟩
      rcases List.mem_map.mp htrace with ⟨rest, hrest, heq⟩
      subst trace
      rcases histories_head layers s f rest hrest with ⟨tail, rfl⟩
      simpa using ih s f (f :: tail) hrest

/-- If the endpoint lists are injective, each layer of every enumerated
history is injective: distinct paths never share a layered vertex. -/
theorem histories_vertex_disjoint (layers : List (Matrix V V R)) (s t : ι → V)
    (hs : Injective s) (ht : Injective t) (trace : List (ι → V))
    (htrace : trace ∈ histories layers s t) :
    ∀ state ∈ trace, Injective state := by
  classical
  induction layers generalizing s t trace with
  | nil =>
      by_cases h : s = t
      · subst t
        simp [histories] at htrace
        subst trace
        intro state hstate
        simp only [List.mem_singleton] at hstate
        subst state
        exact hs
      · simp [histories, h] at htrace
  | cons A layers ih =>
      simp only [histories] at htrace
      rcases List.mem_flatMap.mp htrace with ⟨f, hf, htrace⟩
      rcases List.mem_map.mp htrace with ⟨rest, hrest, heq⟩
      subst trace
      have hfi : Injective f := (mem_filter.mp (mem_toList.mp hf)).2
      intro state hstate
      rcases List.mem_cons.mp hstate with heq | hmem
      · subst state
        exact ht
      · exact ih s f hs hfi rest hrest state hmem

theorem list_sum_map_flatMap {α β : Type*} (xs : List α) (g : α → List β)
    (f : β → R) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

/-- The concrete history enumeration has precisely the independently defined
path-family weight. -/
theorem histories_weight_sum (layers : List (Matrix V V R)) (s t : ι → V) :
    ((histories layers s t).map (historyWeight layers)).sum =
      disjointWeight layers s t := by
  classical
  induction layers generalizing s t with
  | nil =>
      by_cases h : s = t
      · subst t
        simp [histories, historyWeight, disjointWeight]
      · simp [histories, historyWeight, disjointWeight, h]
  | cons A layers ih =>
      rw [histories, list_sum_map_flatMap, Finset.sum_map_toList]
      simp only [disjointWeight]
      apply Finset.sum_congr rfl
      intro f _
      rw [List.map_map]
      have hm :
          (histories layers s f).map (fun trace => historyWeight (A :: layers) (t :: trace)) =
          (histories layers s f).map
            (fun trace => historyWeight layers trace * stepWeight A f t) := by
        apply List.map_congr_left
        intro trace htrace
        rcases histories_head layers s f trace htrace with ⟨rest, rfl⟩
        rfl
      rw [show (historyWeight (A :: layers) ∘ List.cons t) =
          (fun trace => historyWeight (A :: layers) (t :: trace)) from rfl]
      rw [hm, List.sum_map_mul_right, ih]

/-- A finite layered-network determinant equals the signed sum of products
of edge weights over the actual vertex histories enumerated above. -/
theorem det_transfer_eq_signed_histories (layers : List (Matrix V V R))
    (s t : ι → V) :
    ((transfer layers).submatrix s t).det =
      ∑ σ : Perm ι, ε σ *
        ((histories layers (s ∘ σ) t).map (historyWeight layers)).sum := by
  rw [det_transfer_eq_signed_disjointWeight]
  simp only [signedDisjointWeight, histories_weight_sum]

/-- Read a layer of a concrete history, using any supplied default outside
the history. All subsequent lemmas stay inside its actual length. -/
def stateAt (trace : List (ι → V)) (fallback : ι → V) (u : ℕ) : ι → V :=
  ((trace)[u]?).getD fallback

theorem stateAt_head (layers : List (Matrix V V R)) (s t fallback : ι → V)
    (trace : List (ι → V)) (htrace : trace ∈ histories layers s t) :
    stateAt trace fallback 0 = t := by
  rcases histories_head layers s t trace htrace with ⟨rest,rfl⟩
  rfl

theorem stateAt_last (layers : List (Matrix V V R)) (s t fallback : ι → V)
    (trace : List (ι → V)) (htrace : trace ∈ histories layers s t) :
    stateAt trace fallback layers.length = s := by
  classical
  induction layers generalizing s t trace with
  | nil =>
    by_cases h : s = t
    · subst t
      simpa using stateAt_head [] s s fallback trace htrace
    · simp [histories,h] at htrace
  | cons A layers ih =>
    simp only [histories] at htrace
    rcases List.mem_flatMap.mp htrace with ⟨f,_,htrace⟩
    rcases List.mem_map.mp htrace with ⟨rest,hrest,heq⟩
    subst trace
    simpa [stateAt] using ih s f rest hrest

theorem stateAt_injective (layers : List (Matrix V V R)) (s t fallback : ι → V)
    (hs : Injective s) (ht : Injective t) (trace : List (ι → V))
    (htrace : trace ∈ histories layers s t) (u : ℕ) (hu : u ≤ layers.length) :
    Injective (stateAt trace fallback u) := by
  have hlen := histories_length layers s t trace htrace
  have hui : u < trace.length := by omega
  have hmem : stateAt trace fallback u ∈ trace := by
    simp only [stateAt, List.getElem?_eq_getElem hui, Option.getD_some]
    exact List.getElem_mem hui
  exact histories_vertex_disjoint layers s t hs ht trace htrace _ hmem

/-- A nonzero path-family weight forces every individual transition on
every path to have nonzero weight. -/
theorem historyWeight_nonzero_step (layers : List (Matrix V V R))
    (s t fallback : ι → V) (trace : List (ι → V))
    (htrace : trace ∈ histories layers s t) (hw : historyWeight layers trace ≠ 0)
    (u : ℕ) (hu : u < layers.length) (i : ι) :
    (layers[u]?.getD 0) (stateAt trace fallback (u+1) i)
      (stateAt trace fallback u i) ≠ 0 := by
  classical
  induction layers generalizing s t trace u with
  | nil => simp at hu
  | cons A layers ih =>
    simp only [histories] at htrace
    rcases List.mem_flatMap.mp htrace with ⟨f,_,htrace⟩
    rcases List.mem_map.mp htrace with ⟨rest,hrest,heq⟩
    subst trace
    rcases histories_head layers s f rest hrest with ⟨tail,rfl⟩
    change historyWeight layers (f::tail) * stepWeight A f t ≠ 0 at hw
    have hw₁ : historyWeight layers (f::tail) ≠ 0 :=
      fun h => hw (by rw [h,zero_mul])
    have hw₂ : stepWeight A f t ≠ 0 := fun h => hw (by rw [h,mul_zero])
    cases u with
    | zero =>
      change A (f i) (t i) ≠ 0
      intro hz
      apply hw₂
      exact Finset.prod_eq_zero (mem_univ i) hz
    | succ u =>
      have hult : u < layers.length := by simpa using hu
      simpa [stateAt] using ih s f (f::tail) hrest hw₁ u hult

/-- Each concrete history is enumerated exactly once. -/
theorem histories_nodup (layers : List (Matrix V V R)) (s t : ι → V) :
    (histories layers s t).Nodup := by
  classical
  induction layers generalizing s t with
  | nil => by_cases h : s = t <;> simp [histories,h]
  | cons A layers ih =>
    rw [histories,List.nodup_flatMap]
    constructor
    · intro f _
      exact (ih s f).map (fun _ _ h => List.cons.inj h |>.2)
    · apply (Finset.nodup_toList _).imp
      intro f g hfg
      apply List.disjoint_left.mpr
      intro tr htrf htrg
      rcases List.mem_map.mp htrf with ⟨rf,hrf,heqf⟩
      rcases List.mem_map.mp htrg with ⟨rg,hrg,heqg⟩
      have heq : rf = rg := List.cons.inj (heqf.trans heqg.symm) |>.2
      subst rg
      rcases histories_head layers s f rf hrf with ⟨tf,rfl⟩
      rcases histories_head layers s g (f::tf) hrg with ⟨tg,hg⟩
      exact hfg (List.cons.inj hg).1

/-- Construct a concrete trace from its time-indexed states. -/
def traceOfStates : ℕ → (ℕ → (ι → V)) → List (ι → V)
  | 0,z => [z 0]
  | n+1,z => z 0 :: traceOfStates n (fun t => z (t+1))

theorem traceOfStates_length (n : ℕ) (z : ℕ → (ι → V)) :
    (traceOfStates n z).length = n+1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [traceOfStates,ih]

theorem stateAt_traceOfStates (n : ℕ) (z : ℕ → (ι → V)) (fallback : ι → V)
    (u : ℕ) (hu : u ≤ n) : stateAt (traceOfStates n z) fallback u = z u := by
  induction n generalizing z u with
  | zero =>
    have : u = 0 := by omega
    subst u
    rfl
  | succ n ih =>
    cases u with
    | zero => rfl
    | succ u =>
      simpa [traceOfStates,stateAt] using ih (fun t => z (t+1)) u (by omega)

theorem traceOfStates_mem (layers : List (Matrix V V R)) (z : ℕ → (ι → V))
    (hz : ∀ u, u ≤ layers.length → Injective (z u)) :
    traceOfStates layers.length z ∈ histories layers (z layers.length) (z 0) := by
  classical
  induction layers generalizing z with
  | nil => simp [traceOfStates,histories]
  | cons A layers ih =>
    simp only [histories,List.length_cons,traceOfStates]
    apply List.mem_flatMap.mpr
    refine ⟨z 1,?_,?_⟩
    · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz 1 (by simp)⟩)
    · apply List.mem_map.mpr
      refine ⟨traceOfStates layers.length (fun u => z (u+1)),?_,rfl⟩
      exact ih _ (fun u hu => hz (u+1) (by simpa using hu))

theorem historyWeight_traceOfStates (layers : List (Matrix V V R)) (z : ℕ → (ι → V)) :
    historyWeight layers (traceOfStates layers.length z) =
      ∏ u ∈ Finset.range layers.length,
        stepWeight ((layers[u]?).getD 0) (z (u+1)) (z u) := by
  classical
  induction layers generalizing z with
  | nil => simp [traceOfStates,historyWeight]
  | cons A layers ih =>
    have head : ∃ rest, traceOfStates layers.length (fun u => z (u+1)) = z 1 :: rest := by
      cases layers.length <;> simp [traceOfStates]
    rcases head with ⟨rest,hrest⟩
    simp only [List.length_cons,traceOfStates]
    rw [hrest,historyWeight,← hrest,ih,Finset.prod_range_succ']
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]

theorem list_eq_of_stateAt_eq (a b : List (ι → V)) (fallback : ι → V)
    (hlen : a.length = b.length)
    (heq : ∀ u, u < a.length → stateAt a fallback u = stateAt b fallback u) : a = b := by
  apply List.ext_getElem hlen
  intro u hua hub
  have h := heq u hua
  simpa only [stateAt,List.getElem?_eq_getElem hua,List.getElem?_eq_getElem hub,
    Option.getD_some] using h

end FanIdentity.Full.PathDeterminants
