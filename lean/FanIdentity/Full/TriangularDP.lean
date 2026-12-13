import FanIdentity.Full.TriangularNetwork

/-! Dynamic programming characterization of the literal triangular-panel
transfer. This connects the diagonal-layer construction to any topological
vertex sweep of the same weighted grid. -/
set_option autoImplicit false
namespace FanIdentity.Full.TriangularNetwork

open scoped BigOperators
open PathDeterminants

variable {R : Type*} [CommRing R] [Nontrivial R]

theorem transfer_append {V : Type*} [Fintype V] [DecidableEq V]
    (L K : List (Matrix V V R)) :
    transfer (L ++ K) = transfer K * transfer L := by
  induction L with
  | nil => simp [transfer]
  | cons A L ih => simp [transfer, ih, Matrix.mul_assoc]

def prefixLayers (n : Nat) (x : Nat → Nat → Rˣ) (d : Nat) :=
  (List.range d).map (layer n x)

def activeTransfer (n : Nat) (x : Nat → Nat → Rˣ) (d : Nat)
    (i s : Fin (n+1)) : R :=
  transfer (prefixLayers n x d) (Sum.inl i) (Sum.inl s)

theorem prefix_transfer_succ (n : Nat) (x : Nat → Nat → Rˣ) (d : Nat) :
    transfer (prefixLayers n x (d+1)) = layer n x d * transfer (prefixLayers n x d) := by
  simp only [prefixLayers, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  rw [transfer_append]
  simp only [transfer, Matrix.one_mul]

theorem activeTransfer_zero (n : Nat) (x : Nat → Nat → Rˣ) (i s : Fin (n+1)) :
    activeTransfer n x 0 i s = if i = s then 1 else 0 := by
  simp [activeTransfer, prefixLayers, transfer, Matrix.one_apply]

theorem activeTransfer_succ (n : Nat) (x : Nat → Nat → Rˣ) (d : Nat)
    (i s : Fin (n+1)) (hi : i.val < n) :
    activeTransfer n x (d+1) i s =
      (↑(x (i.val+1) (i.val+d+2) / x (i.val+1) (i.val+d+1)) : R) *
        activeTransfer n x d i s +
      ↑(x i.val (i.val+d+1) / x (i.val+1) (i.val+d+1)) *
        activeTransfer n x d ⟨i.val+1, by omega⟩ s := by
  classical
  let j : Fin (n+1) := ⟨i.val+1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
  have hj (b : Fin (n+1)) : b.val = i.val+1 ↔ b=j := by
    change b.val = j.val ↔ b=j
    exact Fin.ext_iff.symm
  unfold activeTransfer
  rw [prefix_transfer_succ, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [layer, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [hj]
  rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ i)]
  simp only [ite_true]
  have hs : (∑ b ∈ Finset.univ \ {i},
      (if b = i then (↑(x (i.val+1) (i.val+d+2) / x (i.val+1) (i.val+d+1)) : R)
       else if b=j then ↑(x i.val (i.val+d+1) / x (i.val+1) (i.val+d+1)) else 0) *
        transfer (prefixLayers n x d) (Sum.inl b) (Sum.inl s)) =
      ↑(x i.val (i.val+d+1) / x (i.val+1) (i.val+d+1)) *
        transfer (prefixLayers n x d) (Sum.inl j) (Sum.inl s) := by
    rw [Finset.sum_eq_single j]
    · simp [hji]
    · intro b hb hbj
      have hbi : b ≠ i := by simpa using (Finset.mem_sdiff.mp hb).2
      simp [hbi,hbj]
    · intro hjnot
      exact False.elim (hjnot (by simp [hji]))
  rw [hs]

theorem waiting_prefix_succ (n : Nat) (x : Nat → Nat → Rˣ) (d : Nat)
    (J s : Fin (n+1)) :
    transfer (prefixLayers n x (d+1)) (Sum.inr J) (Sum.inl s) =
      (if d=J.val then activeTransfer n x d 0 s else 0) +
      (if J.val<d then transfer (prefixLayers n x d) (Sum.inr J) (Sum.inl s) else 0) := by
  classical
  rw [prefix_transfer_succ, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [layer]
  by_cases hd : d=J.val <;> by_cases hj : J.val<d <;>
    simp [hd,hj,ite_mul,activeTransfer]

theorem waiting_transfer (n : Nat) (x : Nat → Nat → Rˣ) (d : Nat)
    (J s : Fin (n+1)) (hJ : J.val < d) :
    transfer (prefixLayers n x d) (Sum.inr J) (Sum.inl s) =
      activeTransfer n x J.val 0 s := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [waiting_prefix_succ]
    by_cases heq : d=J.val
    · simp [heq]
    · have hlt : J.val<d := by omega
      simp [heq,hlt,ih hlt]

theorem panelMatrix_eq_activeTransfer (n : Nat) (x : Nat → Nat → Rˣ)
    (i j : Fin n) :
    panelMatrix n x i j = activeTransfer n x j.val 0 i.castSucc := by
  change transfer (prefixLayers n x n) (Sum.inr j.castSucc) (Sum.inl i.castSucc) = _
  exact waiting_transfer n x n j.castSucc i.castSucc j.isLt

/-- Any values satisfying the literal two-neighbour grid recursion agree
with the diagonal-layer transfer, including the diagonal boundary. -/
theorem grid_dp_unique (n : Nat) (x : Nat → Nat → Rˣ) (s : Fin n)
    (F : Nat → Nat → R)
    (hboundary : ∀ i, i<n → F i i = if i=s.val then 1 else 0)
    (hstep : ∀ i j, i<j → j<n →
      F i j = (↑(x (i+1) (j+1) / x (i+1) j) : R) * F i (j-1) +
        ↑(x i j / x (i+1) j) * F (i+1) j)
    (u v : Nat) (huv : u≤v) (hv : v<n) :
    F u v = activeTransfer n x (v-u) ⟨u,by omega⟩ s.castSucc := by
  have hall : ∀ d u v, v-u=d → (huv : u≤v) → (hv : v<n) →
      F u v = activeTransfer n x d ⟨u,by omega⟩ s.castSucc := by
    intro d
    induction d with
    | zero =>
      intro u v heq huv hv
      have huv' : v=u := by omega
      subst v
      rw [hboundary u (by omega), activeTransfer_zero]
      simp only [Fin.ext_iff, Fin.val_mk, Fin.val_castSucc]
    | succ d ih =>
      intro u v heq huv hv
      have hlt : u<v := by omega
      have hdv : v=u+d+1 := by omega
      rw [hstep u v hlt hv,
        activeTransfer_succ n x d ⟨u,by omega⟩ s.castSucc (by change u<n; omega)]
      rw [ih u (v-1) (by omega) (by omega) (by omega),
        ih (u+1) v (by omega) (by omega) hv]
      simp only [Fin.val_mk, hdv]
  exact hall (v-u) u v rfl huv hv

theorem panelMatrix_of_grid_dp (n : Nat) (x : Nat → Nat → Rˣ) (s j : Fin n)
    (F : Nat → Nat → R)
    (hboundary : ∀ i, i<n → F i i = if i=s.val then 1 else 0)
    (hstep : ∀ i j, i<j → j<n →
      F i j = (↑(x (i+1) (j+1) / x (i+1) j) : R) * F i (j-1) +
        ↑(x i j / x (i+1) j) * F (i+1) j) :
    F 0 j.val = panelMatrix n x s j := by
  rw [panelMatrix_eq_activeTransfer]
  simpa using grid_dp_unique n x s F hboundary hstep 0 j.val (Nat.zero_le _) j.isLt

/-- The same dynamic-programming identification for arbitrary diagonal
boundary data. This is the panel-to-panel composition interface. -/
theorem grid_dp_boundary (n : Nat) (x : Nat → Nat → Rˣ) (B : Fin n → R)
    (F : Nat → Nat → R)
    (hboundary : ∀ (i : Fin n), F i.val i.val = B i)
    (hstep : ∀ i j, i<j → j<n →
      F i j = (↑(x (i+1) (j+1) / x (i+1) j) : R) * F i (j-1) +
        ↑(x i j / x (i+1) j) * F (i+1) j)
    (u v : Nat) (huv : u≤v) (hv : v<n) :
    F u v = ∑ s : Fin n,
      activeTransfer n x (v-u) ⟨u,by omega⟩ s.castSucc * B s := by
  classical
  have hall : ∀ d u v, v-u=d → (huv : u≤v) → (hv : v<n) →
      F u v = ∑ s : Fin n, activeTransfer n x d ⟨u,by omega⟩ s.castSucc * B s := by
    intro d
    induction d with
    | zero =>
      intro u v heq huv hv
      have huv' : v=u := by omega
      subst v
      rw [hboundary ⟨u,by omega⟩]
      simp_rw [activeTransfer_zero]
      have heq (s : Fin n) : (⟨u,by omega⟩ : Fin (n+1)) = s.castSucc ↔
          (⟨u,by omega⟩ : Fin n) = s := by simp [Fin.ext_iff]
      simp only [heq, ite_mul, one_mul, zero_mul]
      simp
    | succ d ih =>
      intro u v heq huv hv
      have hlt : u<v := by omega
      have hdv : v=u+d+1 := by omega
      rw [hstep u v hlt hv,
        ih u (v-1) (by omega) (by omega) (by omega),
        ih (u+1) v (by omega) (by omega) hv]
      simp_rw [activeTransfer_succ n x d ⟨u,by omega⟩ _ (by change u<n; omega),
        add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      simp only [hdv]
  exact hall (v-u) u v rfl huv hv

theorem panelMatrix_of_boundary_dp (n : Nat) (x : Nat → Nat → Rˣ)
    (B : Fin n → R) (j : Fin n) (F : Nat → Nat → R)
    (hboundary : ∀ (i : Fin n), F i.val i.val = B i)
    (hstep : ∀ i j, i<j → j<n →
      F i j = (↑(x (i+1) (j+1) / x (i+1) j) : R) * F i (j-1) +
        ↑(x i j / x (i+1) j) * F (i+1) j) :
    F 0 j.val = ∑ s : Fin n, panelMatrix n x s j * B s := by
  simp_rw [panelMatrix_eq_activeTransfer]
  simpa using grid_dp_boundary n x B F hboundary hstep 0 j.val (Nat.zero_le _) j.isLt

end FanIdentity.Full.TriangularNetwork
