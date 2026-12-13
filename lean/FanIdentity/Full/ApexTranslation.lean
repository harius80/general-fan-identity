import FanIdentity.Full.RecurrenceUniqueness
import FanIdentity.Full.TargetCoordinates
import FanIdentity.Full.FanSeedCoordinates

/-! Translation of the restricted simplex at a positive apex coordinate. -/
set_option autoImplicit false
namespace FanIdentity.Full
open scoped BigOperators

def shiftApex (s : Int) (q : IntegerPoint) : IntegerPoint :=
  fun i => q i + if i=0 then s else 0

@[simp] theorem shiftApex_zero (s : Int) (q : IntegerPoint) :
    shiftApex s q 0 = q 0 + s := by simp [shiftApex]

theorem shiftApex_nonzero (s : Int) (q : IntegerPoint) {i : Nat} (hi : i≠0) :
    shiftApex s q i = q i := by simp [shiftApex,hi]

theorem shiftApex_pointMove (s : Int) (q : IntegerPoint) (a b : Nat) :
    shiftApex s (pointMove q a b) = pointMove (shiftApex s q) a b := by
  funext i
  simp only [shiftApex,pointMove]
  omega

theorem shiftApex_valid {d : Nat} {n s : Int} {q : IntegerPoint}
    (hd : 0<d) (hs : 0≤s) (hq : OnSimplex d n q) :
    OnSimplex d (n+s) (shiftApex s q) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have hi := hq.1 i
    simp only [shiftApex]
    split_ifs <;> omega
  · intro i hi
    simp [shiftApex,show i≠0 by omega,hq.2.1 i hi]
  · simp only [shiftApex,Finset.sum_add_distrib]
    simp [hq.2.2,Finset.mem_range,hd]

theorem fanSweep_shiftApex {R : Type*} {d : Nat} {n s : Int}
    (combine : R → R → R → R → R → R) (H : IntegerPoint → R)
    (hd : 0<d) (hs : 0≤s)
    (hH : SatisfiesFanSweep d (n+s) combine H) :
    SatisfiesFanSweep d n combine (fun q => H (shiftApex s q)) := by
  intro q hq u v hu huv hv hqu hqv
  have he := hH (shiftApex s q) (shiftApex_valid hd hs hq) u v hu huv hv
    (by simpa [shiftApex_nonzero s q (by omega : u≠0)] using hqu)
    (by simpa [shiftApex_nonzero s q (by omega : v≠0)] using hqv)
  simpa only [shiftApex_pointMove] using he

theorem shiftApex_panel (n s t i j : Nat) (hj : j≤n) :
    shiftApex s (fanPanelPoint n t i j) = fanPanelPoint (n+s) t i j := by
  funext a
  simp only [shiftApex,fanPanelPoint]
  split_ifs <;> omega

theorem shiftApex_spoke (n s t j : Nat) (hj : j≤n) :
    shiftApex s (fanSpokePoint n t j) = fanSpokePoint (n+s) t j := by
  funext a
  simp only [shiftApex,fanSpokePoint]
  split_ifs <;> omega

theorem shiftedTarget_valid (k n s : Nat) (a : Nat → Nat)
    (hsum : (∑ i ∈ Finset.range (k+1), a i) = n) :
    OnSimplex (k+2) (n+s) (shiftApex s (targetPoint k a)) := by
  exact shiftApex_valid (by omega) (by omega) (targetPoint_valid k n a hsum)

end FanIdentity.Full
