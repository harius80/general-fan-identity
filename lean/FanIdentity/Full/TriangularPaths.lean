import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Init
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Concrete paths in the triangular panel network

A vertex `(i,j)` is recorded at reverse time `t = j-i` by its first
coordinate `i`.  Both allowed directed edges decrease `t` by one.
Consequently a path from `(0,J)` is exactly a natural-valued height
sequence which ends at zero at time `J` and whose backward increments
are zero or minus one.  This coordinate model retains the actual
vertices of the network: at time `t` the vertex is `(height t,height t+t)`.
-/

set_option autoImplicit false

namespace FanIdentity.Full.TriangularPaths

structure Path (J : ℕ) where
  height : ℕ → ℕ
  zero_beyond : ∀ t, J ≤ t → height t = 0
  step : ∀ t, height (t+1) ≤ height t ∧ height t ≤ height (t+1)+1

namespace Path

variable {J K : ℕ}

@[ext] theorem ext {p q : Path J} (h : p.height = q.height) : p = q := by
  cases p
  cases q
  cases h
  rfl

def sink (p : Path J) : ℕ := p.height 0

def vertex (p : Path J) (t : ℕ) : ℕ × ℕ := (p.height t, p.height t + t)

theorem source (p : Path J) : p.height J = 0 := p.zero_beyond J (le_refl J)

theorem height_le_add (p : Path J) (t d : ℕ) : p.height t ≤ p.height (t+d)+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := (p.step (t+d)).2
    simp only [Nat.add_succ, Nat.add_zero] at *
    omega

theorem height_antitone (p : Path J) : Antitone p.height := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih => exact (p.step b).1.trans ih

theorem height_le_sink (p : Path J) (t : ℕ) : p.height t ≤ p.sink :=
  p.height_antitone (Nat.zero_le t)

theorem height_le_remaining (p : Path J) (t : ℕ) : p.height t ≤ J-t := by
  by_cases ht : t ≤ J
  · have h := p.height_le_add t (J-t)
    have heq : t+(J-t) = J := by omega
    rw [heq, p.source] at h
    omega
  · rw [p.zero_beyond t (by omega)]
    exact Nat.zero_le _

theorem vertex_valid (p : Path J) (t : ℕ) (ht : t ≤ J) :
    (p.vertex t).1 ≤ (p.vertex t).2 ∧ (p.vertex t).2 ≤ J := by
  have h := p.height_le_remaining t
  simp only [vertex]
  omega

/-- The two reverse-time possibilities are exactly the two directed arcs
of the triangular network, read from source to sink. -/
theorem edge_cases (p : Path J) (t : ℕ) :
    p.height t = p.height (t+1) ∨ p.height t = p.height (t+1)+1 := by
  have h := p.step t
  omega

def Disjoint (p : Path J) (q : Path K) : Prop :=
  ∀ t, t ≤ J → t ≤ K → p.height t ≠ q.height t

theorem disjoint_iff_vertices (p : Path J) (q : Path K) :
    p.Disjoint q ↔ ∀ a b, a ≤ J → b ≤ K → p.vertex a ≠ q.vertex b := by
  constructor
  · intro h a b ha hb heq
    have heq₁ := congrArg Prod.fst heq
    have heq₂ := congrArg Prod.snd heq
    simp only [vertex] at heq₁ heq₂
    have : a = b := by omega
    subst b
    exact h a ha hb heq₁
  · intro h t htJ htK heq
    exact h t t htJ htK (by simp only [vertex, heq])

/-- Disjoint paths starting at ordered left-boundary vertices stay strictly
ordered at every reverse time at which both are present. -/
theorem disjoint_order (p : Path J) (q : Path K) (hJK : J < K)
    (hd : p.Disjoint q) (t : ℕ) (ht : t ≤ J) : p.height t < q.height t := by
  apply Nat.decreasingInduction (motive := fun t _ => p.height t < q.height t) _ _ ht
  · intro u hu ih
    have hp := (p.step u).2
    have hq := (q.step u).1
    have hne := hd u (by omega) (by omega)
    omega
  · have hne := hd J (le_refl J) (by omega)
    rw [p.source] at *
    omega

theorem disjoint_sink_order (p : Path J) (q : Path K) (hJK : J < K)
    (hd : p.Disjoint q) : p.sink < q.sink :=
  p.disjoint_order q hJK hd 0 (Nat.zero_le J)

end Path

/-- The forced chamber path: raise the first coordinate immediately, then
decrease the second coordinate.  `d` is the offset of the first source. -/
def chamberPath (d l : ℕ) : Path (d+l) where
  height t := min l (d+l-t)
  zero_beyond := by intro t ht; simp [Nat.sub_eq_zero_of_le ht]
  step := by intro t; omega

@[simp] theorem chamberPath_sink (d l : ℕ) : (chamberPath d l).sink = l := by
  simp [Path.sink, chamberPath]

theorem chamberPaths_disjoint (d l m : ℕ) (hlm : l < m) :
    (chamberPath d l).Disjoint (chamberPath d m) := by
  intro t htl htm
  simp only [chamberPath]
  omega

/-- Any nonintersecting family with consecutively indexed sources and sinks
has the identity endpoint permutation. -/
theorem chamber_endpoint_permutation {r d : ℕ} (σ : Equiv.Perm (Fin r))
    (p : (l : Fin r) → Path (d+l.val))
    (hsink : ∀ l, (p l).sink = (σ l).val)
    (hd : ∀ l m, l < m → (p l).Disjoint (p m)) : σ = Equiv.refl _ := by
  have hmono : StrictMono σ := by
    intro l m hlm
    have h := (p l).disjoint_sink_order (p m) (by omega) (hd l m hlm)
    rw [hsink l, hsink m] at h
    exact h
  apply Equiv.ext
  intro l
  have hmonoi : StrictMono σ.symm := by
    intro a b hab
    apply hmono.lt_iff_lt.mp
    simpa using hab
  have hi := hmonoi.le_apply (x := σ l)
  exact le_antisymm (by simpa using hi) hmono.le_apply

/-- Every order-preserving disjoint chamber family is forced, path by path. -/
theorem chamber_family_unique {r d : ℕ}
    (p : (l : Fin r) → Path (d+l.val))
    (hsink : ∀ l, (p l).sink = l.val)
    (hd : ∀ l m, l < m → (p l).Disjoint (p m)) :
    ∀ l, p l = chamberPath d l.val := by
  intro l
  have hall : ∀ a (ha : a < r), p ⟨a,ha⟩ = chamberPath d a := by
    intro a
    induction a with
    | zero =>
      intro ha
      apply Path.ext
      funext t
      have h := (p ⟨0,ha⟩).height_le_sink t
      rw [hsink] at h
      simp only [Fin.val_mk] at h
      simp only [chamberPath]
      omega
    | succ a ih =>
      intro ha
      apply Path.ext
      funext t
      have hup := (p ⟨a+1,ha⟩).height_le_remaining t
      have hs := (p ⟨a+1,ha⟩).height_le_sink t
      rw [hsink] at hs
      simp only [Fin.val_mk] at hup hs
      simp only [chamberPath]
      by_cases ht : t ≤ d+a
      · have hao : a < r := by omega
        have hord := (p ⟨a,hao⟩).disjoint_order (p ⟨a+1,ha⟩)
          (by simp) (hd ⟨a,hao⟩ ⟨a+1,ha⟩ (by simp)) t ht
        rw [ih hao] at hord
        simp only [chamberPath] at hord
        omega
      · have hz := (p ⟨a+1,ha⟩).zero_beyond t (by simpa only [Fin.val_mk] using (show d+(a+1) ≤ t by omega))
        omega
  exact hall l.val l.isLt

section Weights

open scoped BigOperators
variable {G : Type*} [CommGroup G]

/-- The actual arc weight from the vertex at reverse time `t+1` to the
vertex at reverse time `t`. -/
def Path.arcWeight {J : ℕ} (p : Path J) (x : ℕ → ℕ → G) (t : ℕ) : G :=
  let a := p.height (t+1)
  if p.height t = a then
    x (a+1) (a+t+2) / x (a+1) (a+t+1)
  else x a (a+t+1) / x (a+1) (a+t+1)

def Path.weight {J : ℕ} (p : Path J) (x : ℕ → ℕ → G) : G :=
  ∏ t ∈ Finset.range J, p.arcWeight x t

theorem chamber_arcWeight_low (x : ℕ → ℕ → G) (d l t : ℕ) (ht : t < d) :
    (chamberPath d l).arcWeight x t =
      x (l+1) (l+t+2) / x (l+1) (l+t+1) := by
  have h₀ : min l (d+l-t) = l := by omega
  have h₁ : min l (d+l-(t+1)) = l := by omega
  simp [Path.arcWeight, chamberPath, h₀, h₁]

theorem chamber_arcWeight_high (x : ℕ → ℕ → G) (d l t : ℕ) (ht : t < l) :
    (chamberPath d l).arcWeight x (d+t) =
      x (l-1-t) (d+l) / x (l-t) (d+l) := by
  have h₀ : min l (d+l-(d+t)) = l-t := by omega
  have h₁ : min l (d+l-(d+t+1)) = l-1-t := by omega
  have hne : l-t ≠ l-1-t := by omega
  have hj : l-1-t+(d+t)+1 = d+l := by omega
  have hi : l-1-t+1 = l-t := by omega
  simp only [Path.arcWeight, chamberPath, h₀, h₁, if_neg hne, hj, hi]

/-- Evaluation of the forced path by telescoping its two straight segments. -/
theorem chamber_path_weight (x : ℕ → ℕ → G) (d l : ℕ) :
    (chamberPath d l).weight x =
      (x 0 (d+l) / x l (d+l)) *
        (x (l+1) (d+l+1) / x (l+1) (l+1)) := by
  rw [Path.weight, Finset.prod_range_add]
  have hlo : (∏ t ∈ Finset.range d, (chamberPath d l).arcWeight x t) =
      x (l+1) (d+l+1) / x (l+1) (l+1) := by
    calc
      _ = ∏ t ∈ Finset.range d,
          x (l+1) (l+t+2) / x (l+1) (l+t+1) := by
        apply Finset.prod_congr rfl
        intro t ht
        exact chamber_arcWeight_low x d l t (Finset.mem_range.mp ht)
      _ = _ := by
        convert Finset.prod_range_div (fun t => x (l+1) (l+t+1)) d using 1 <;>
          simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hhi : (∏ t ∈ Finset.range l, (chamberPath d l).arcWeight x (d+t)) =
      x 0 (d+l) / x l (d+l) := by
    calc
      _ = ∏ t ∈ Finset.range l, x (l-1-t) (d+l) / x (l-t) (d+l) := by
        apply Finset.prod_congr rfl
        intro t ht
        exact chamber_arcWeight_high x d l t (Finset.mem_range.mp ht)
      _ = ∏ t ∈ Finset.range l, x (l-1-t) (d+l) / x (l-1-t+1) (d+l) := by
        apply Finset.prod_congr rfl
        intro t ht
        rw [show l-1-t+1 = l-t by have := Finset.mem_range.mp ht; omega]
      _ = ∏ t ∈ Finset.range l, x t (d+l) / x (t+1) (d+l) :=
        Finset.prod_range_reflect (fun t => x t (d+l) / x (t+1) (d+l)) l
      _ = _ := Finset.prod_range_div' (fun t => x t (d+l)) l
  rw [hlo, hhi, mul_comm]

/-- Gauge each path by its output diagonal divided by its input diagonal.
The product of the unique chamber family is the desired panel coordinate.
This identity includes the empty minor. -/
theorem normalized_chamber_family_weight (x : ℕ → ℕ → G) (d r : ℕ) :
    (∏ l ∈ Finset.range r,
      (x (l+1) (l+1) / x 0 (d+l+1)) * (chamberPath d l).weight x) =
      x r (d+r) / x 0 (d+r) := by
  simp_rw [chamber_path_weight]
  have hfactor : ∀ l,
      (x (l+1) (l+1) / x 0 (d+l+1)) *
        ((x 0 (d+l) / x l (d+l)) *
          (x (l+1) (d+l+1) / x (l+1) (l+1))) =
      (x (l+1) (d+(l+1)) / x 0 (d+(l+1))) /
        (x l (d+l) / x 0 (d+l)) := by
    intro l
    simp only [Nat.add_assoc, div_eq_mul_inv, mul_inv_rev, inv_inv]
    calc
      _ = (x (l+1) (l+1) * (x (l+1) (l+1))⁻¹) *
          ((x (l+1) (d+(l+1)) * (x 0 (d+(l+1)))⁻¹) *
            (x 0 (d+l) * (x l (d+l))⁻¹)) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, one_mul]
  simp_rw [hfactor]
  simpa using Finset.prod_range_div (fun l => x l (d+l) / x 0 (d+l)) r

end Weights

end FanIdentity.Full.TriangularPaths
