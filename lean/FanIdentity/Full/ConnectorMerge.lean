import FanIdentity.Full.Graph
import Mathlib.Data.Bool.Basic

/-! A generic, explicit split-to-merged matching construction. The merged
black vertices are the untouched vertices and one vertex per connector. -/
noncomputable section
namespace FanIdentity.Full.ConnectorMerge
attribute [local instance] Classical.propDecidable
variable {B W C : Type*}

/-- A connector joins exactly two distinct black vertices, and different
connectors have disjoint endpoint pairs. -/
structure Pairs (B C : Type*) where
  endpoint : C → Bool → B
  injective : Function.Injective (fun z : C × Bool => endpoint z.1 z.2)

namespace Pairs
variable (P : Pairs B C)

def Unpaired (b : B) : Prop := ¬∃c s, P.endpoint c s=b

def MergedBlack := {b : B // P.Unpaired b} ⊕ C

def merge (b : B) : P.MergedBlack :=
  if hp : ∃c s, P.endpoint c s=b then .inr (Classical.choose hp)
  else .inl ⟨b,hp⟩

@[simp] theorem merge_endpoint (c : C) (s : Bool) : P.merge (P.endpoint c s)=.inr c := by
  have hp : ∃d t, P.endpoint d t=P.endpoint c s := ⟨c,s,rfl⟩
  simp only [merge,dif_pos hp]
  obtain ⟨t,ht⟩ := Classical.choose_spec hp
  have he : (Classical.choose hp,t)=(c,s) := P.injective ht
  exact congrArg Sum.inr (congrArg Prod.fst he)

@[simp] theorem merge_unpaired (b : {b : B // P.Unpaired b}) : P.merge b.val=.inl b := by
  simp only [merge,dif_neg b.property]

theorem merge_eq_inl_iff (b : B) (u : {b : B // P.Unpaired b}) :
    P.merge b=.inl u ↔ b=u.val := by
  constructor
  · intro he
    by_cases hp : ∃c s, P.endpoint c s=b
    · rw [merge,dif_pos hp] at he
      exact False.elim (Sum.noConfusion he)
    · rw [merge,dif_neg hp] at he
      exact congrArg Subtype.val (Sum.inl.inj he)
  · rintro rfl
    exact P.merge_unpaired u

theorem merge_eq_inr_iff (b : B) (c : C) :
    P.merge b=.inr c ↔ ∃s, b=P.endpoint c s := by
  constructor
  · intro he
    by_cases hp : ∃d s, P.endpoint d s=b
    · rw [merge,dif_pos hp] at he
      have hc := Sum.inr.inj he
      obtain ⟨s,hs⟩ := Classical.choose_spec hp
      rw [hc] at hs
      exact ⟨s,hs.symm⟩
    · rw [merge,dif_neg hp] at he
      exact False.elim (Sum.noConfusion he)
  · rintro ⟨s,rfl⟩
    exact P.merge_endpoint c s

/-- Ordinary edges incident to a merged seam vertex retain both possible
original endpoints. -/
def MergedEdge (E : B → W ⊕ C → Prop) : P.MergedBlack → W → Prop
  | .inl b,w => E b.val (.inl w)
  | .inr c,w => ∃s, E (P.endpoint c s) (.inl w)

variable (E : B → W ⊕ C → Prop)
variable (hconnector : ∀b c, E b (.inr c) ↔ ∃s, b=P.endpoint c s)
variable (M : B ≃ W ⊕ C) (hM : ∀b, E b (M b))
include hconnector hM

/-- Each connector is occupied by one of its own two endpoints. -/
theorem connector_preimage (c : C) : ∃s, M.symm (.inr c)=P.endpoint c s := by
  apply (hconnector _ c).mp
  have h := hM (M.symm (.inr c))
  simpa only [Equiv.apply_symm_apply] using h

def ordinaryInverse (w : W) : P.MergedBlack := P.merge (M.symm (.inl w))

/-- Two distinct ordinary matched edges cannot collapse onto the same
merged vertex: its connector already occupies one endpoint. -/
theorem ordinaryInverse_injective : Function.Injective (P.ordinaryInverse M) := by
  intro w v he
  cases hm : P.merge (M.symm (.inl w)) with
  | inl b =>
    have hw := (P.merge_eq_inl_iff _ b).mp hm
    have hv := (P.merge_eq_inl_iff _ b).mp (he.symm.trans hm)
    exact Sum.inl.inj (M.symm.injective (hw.trans hv.symm))
  | inr c =>
    obtain ⟨s,hs⟩ := (P.merge_eq_inr_iff _ c).mp hm
    obtain ⟨t,ht⟩ := (P.merge_eq_inr_iff _ c).mp (he.symm.trans hm)
    obtain ⟨u,hu⟩ := P.connector_preimage E hconnector M hM c
    have hsu : s≠u := by
      intro hsu
      rw [hsu] at hs
      have he := M.symm.injective (hs.trans hu.symm)
      exact Sum.noConfusion he
    have htu : t≠u := by
      intro htu
      rw [htu] at ht
      have he := M.symm.injective (ht.trans hu.symm)
      exact Sum.noConfusion he
    have hst : s=t := by cases s <;> cases t <;> cases u <;> simp_all
    rw [hst] at hs
    exact Sum.inl.inj (M.symm.injective (hs.trans ht.symm))

/-- Every untouched vertex and every merged seam vertex retains exactly
one ordinary matched edge after the connector is removed. -/
theorem ordinaryInverse_surjective : Function.Surjective (P.ordinaryInverse M) := by
  intro v
  cases v with
  | inl b =>
    cases hm : M b.val with
    | inl w =>
      refine ⟨w,?_⟩
      unfold ordinaryInverse
      rw [←hm,Equiv.symm_apply_apply,P.merge_unpaired]
    | inr c =>
      have he : E b.val (.inr c) := hm ▸ hM b.val
      obtain ⟨s,hs⟩ := (hconnector _ c).mp he
      exact False.elim (b.property ⟨c,s,hs.symm⟩)
  | inr c =>
    obtain ⟨s,hs⟩ := P.connector_preimage E hconnector M hM c
    let b := P.endpoint c (!s)
    cases hm : M b with
    | inl w =>
      refine ⟨w,?_⟩
      unfold ordinaryInverse
      rw [←hm,Equiv.symm_apply_apply]
      exact P.merge_endpoint c (!s)
    | inr d =>
      have he : E b (.inr d) := hm ▸ hM b
      obtain ⟨t,ht⟩ := (hconnector _ d).mp he
      have hp : (c,!s)=(d,t) := P.injective ht
      have hcd : c=d := congrArg Prod.fst hp
      have hpre : M.symm (.inr d)=b := M.symm_apply_eq.mpr hm.symm
      rw [←hcd,hs] at hpre
      have hb : (c,s)=(c,!s) := P.injective hpre
      have hbool := congrArg Prod.snd hb
      cases s <;> simp_all

/-- The explicit ordinary-edge matching after merging all connectors. -/
def matching : P.MergedBlack ≃ W :=
  (Equiv.ofBijective (P.ordinaryInverse M)
    ⟨P.ordinaryInverse_injective E hconnector M hM,
      P.ordinaryInverse_surjective E hconnector M hM⟩).symm

theorem matching_edge (v : P.MergedBlack) :
    P.MergedEdge E v (P.matching E hconnector M hM v) := by
  let w := P.matching E hconnector M hM v
  have hmerge : P.merge (M.symm (.inl w))=v :=
    (Equiv.ofBijective (P.ordinaryInverse M)
      ⟨P.ordinaryInverse_injective E hconnector M hM,
        P.ordinaryInverse_surjective E hconnector M hM⟩).apply_symm_apply v
  have he : E (M.symm (.inl w)) (.inl w) := by
    simpa only [Equiv.apply_symm_apply] using hM (M.symm (.inl w))
  cases v with
  | inl b =>
    have hb := (P.merge_eq_inl_iff _ b).mp hmerge
    simpa only [MergedEdge,←hb] using he
  | inr c =>
    obtain ⟨s,hs⟩ := (P.merge_eq_inr_iff _ c).mp hmerge
    exact ⟨s,hs ▸ he⟩

end Pairs
end FanIdentity.Full.ConnectorMerge
