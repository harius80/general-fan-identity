import FanIdentity.Full.ChipTransfer

/-! A forward vertex sweep has no backward one-particle transfers. -/
set_option autoImplicit false
namespace FanIdentity.Full.ChipTransfer
open scoped BigOperators
variable {R : Type*} [CommRing R] {n : Nat}

theorem full_backward_zero (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (u v : Fin n) (hvu : v<u) : sweepPrefix A n u v=0 := by
  have hall : ∀ d, ∀ u : Fin n, n-1-u.val=d → v<u → sweepPrefix A n u v=0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hu hvu
      rw [full_outgoing_entry A hA u v,if_neg (ne_of_gt hvu),zero_add]
      apply Finset.sum_eq_zero
      intro w hw
      by_cases hwu : w≤u
      · rw [hA u w hwu,zero_mul]
      · have huw : u<w := lt_of_not_ge hwu
        have hr : n-1-w.val<d := by
          have hwn := w.isLt
          change u.val<w.val at huw
          omega
        rw [ih (n-1-w.val) hr w rfl (hvu.trans huw),mul_zero]
  exact hall (n-1-u.val) u rfl hvu

theorem full_diagonal_one (A : Matrix (Fin n) (Fin n) R) (hA : Forward A)
    (u : Fin n) : sweepPrefix A n u u=1 := by
  rw [full_outgoing_entry A hA u u,if_pos rfl]
  have hz : (∑ w : Fin n, A u w * sweepPrefix A n w u)=0 := by
    apply Finset.sum_eq_zero
    intro w hw
    by_cases hwu : w≤u
    · rw [hA u w hwu,zero_mul]
    · rw [full_backward_zero A hA w u (lt_of_not_ge hwu),mul_zero]
  rw [hz,add_zero]

theorem sweep_backward_zero (E : Fin n → Fin n → Prop) [DecidableRel E]
    (W : Fin n → Fin n → Rˣ) (hE : ∀u v,E u v→u<v)
    (u v : Fin n) (hvu : v<u) :
    PathDeterminants.transfer (SweepNetwork.layers E W) u v=0 := by
  rw [sweep_transfer E W hE]
  exact full_backward_zero _ (adjacency_forward E W hE) u v hvu

end FanIdentity.Full.ChipTransfer
