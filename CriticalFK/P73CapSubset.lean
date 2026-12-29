import CriticalFK.P73PointDeletion
import CriticalFK.P73RootCutConnectivity

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

section
variable {α : Type} [Finite α] (S : Set α) (r : α) (hr : r ∉ S)

def capSubset : Set α := {x | x ∈ S ∨ x = r}
def capSubsetRoot : capSubset S r := ⟨r, Or.inr rfl⟩

include hr in
theorem capSubset_old_iff (x : capSubset S r) : x ≠ capSubsetRoot S r ↔ x.val ∈ S := by
  constructor
  · intro hn
    exact x.property.resolve_right (fun he => hn (Subtype.ext he))
  · intro hm he
    have he' : x.val = r := congrArg Subtype.val he
    exact hr (he' ▸ hm)

def capSubsetOld : {x : capSubset S r // x ≠ capSubsetRoot S r} ≃ S :=
  ((Equiv.refl (capSubset S r)).subtypeEquiv (capSubset_old_iff S r hr)).trans
    (nestedSubsetEquiv (capSubset S r) S (fun _ h => Or.inl h))

def capSubsetEquiv : S ⊕ Unit ≃ capSubset S r :=
  (sumCongr (capSubsetOld S r hr).symm (Equiv.refl Unit)).trans
    (deletePointEquiv (capSubsetRoot S r))

theorem capSubsetEquiv_old (x : S) : (capSubsetEquiv S r hr (.inl x)).val = x.val := rfl
theorem capSubsetEquiv_new : capSubsetEquiv S r hr (.inr ()) = capSubsetRoot S r := rfl

theorem capSubset_return (f : Perm α) :
    Function.Semiconj (capSubsetOld S r hr)
      (returnPerm (returnPerm f (capSubset S r)) {x | x ≠ capSubsetRoot S r})
      (returnPerm f S) := by
  have hh := returnPerm_congr (returnPerm f (capSubset S r)) (returnPerm f (capSubset S r))
    (Equiv.refl _) (fun _ => rfl) {x | x ≠ capSubsetRoot S r} {x | x.val ∈ S}
    (capSubset_old_iff S r hr)
  have hn := returnPerm_nested f (capSubset S r) S (fun _ h => Or.inl h)
  intro x
  exact (congrArg (nestedSubsetEquiv (capSubset S r) S (fun _ h => Or.inl h)) (hh x)).trans
    (hn _)

def capSubsetPred (f : Perm α) (hf : returnPerm f (capSubset S r) (capSubsetRoot S r) ≠ capSubsetRoot S r) : S :=
  capSubsetOld S r hr (deletePointPred (returnPerm f (capSubset S r)) (capSubsetRoot S r) hf)

theorem capSubset_rotation (f : Perm α)
    (hf : returnPerm f (capSubset S r) (capSubsetRoot S r) ≠ capSubsetRoot S r) :
    Function.Semiconj (capSubsetEquiv S r hr)
      (pointInsert (returnPerm f S) (capSubsetPred S r hr f hf)) (returnPerm f (capSubset S r)) := by
  have hh := capSubset_return S r hr f
  have hi : Function.Semiconj (capSubsetOld S r hr).symm (returnPerm f S)
      (returnPerm (returnPerm f (capSubset S r)) {x | x ≠ capSubsetRoot S r}) := by
    intro x
    apply (capSubsetOld S r hr).injective
    rw [apply_symm_apply, hh, apply_symm_apply]
  have hp := pointInsert_congr _ _ (capSubsetOld S r hr).symm hi
    (capSubsetPred S r hr f hf) (deletePointPred (returnPerm f (capSubset S r)) (capSubsetRoot S r) hf)
    ((capSubsetOld S r hr).symm_apply_apply _)
  intro x
  exact (congrArg (deletePointEquiv (capSubsetRoot S r)) (hp x)).trans
    (deletePoint_reinsert (returnPerm f (capSubset S r)) (capSubsetRoot S r) hf _)
end

variable {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) (r : Dart n)
  (hr : r.1 ∉ A)

include hr in
theorem component_cap_nonfixed (he : (componentEdges σ A r).Nonempty) :
    returnPerm σ (capSubset (retainedDarts (componentEdges σ A r)) r)
      (capSubsetRoot _ r) ≠ capSubsetRoot _ r := by
  obtain ⟨i, hi⟩ := he
  let d : retainedDarts A := ⟨(i,false), componentEdges_subset σ A r hi⟩
  obtain ⟨b, hb⟩ := component_hits_retained σ A r d
    ((mem_componentEdges σ A r (i,false)).mp hi).2
  have hb' : b.val.1 ∈ componentEdges σ A r :=
    (mem_componentEdges σ A r b.val).mpr ⟨b.property, vertex_cluster_reachable σ A hb⟩
  let b' : capSubset (retainedDarts (componentEdges σ A r)) r := ⟨b.val, Or.inl hb'⟩
  have hs := (returnPerm_sameCycle σ (capSubset (retainedDarts (componentEdges σ A r)) r)
    (capSubsetRoot _ r) b').mpr hb
  intro hf
  have heq := congrArg Subtype.val (hs.eq_of_left hf)
  change r = b.val at heq
  exact hr (heq.symm ▸ b.property)

include hr in
theorem component_cap_predecessor_cycle
    (hf : returnPerm σ (capSubset (retainedDarts (componentEdges σ A r)) r)
      (capSubsetRoot _ r) ≠ capSubsetRoot _ r) :
    ((boundaryPerm σ A)⁻¹).SameCycle r
      (capSubsetPred (retainedDarts (componentEdges σ A r)) r
        (fun h => hr (componentEdges_subset σ A r h)) σ hf).val := by
  let B := componentEdges σ A r
  let S := capSubset (retainedDarts B) r
  let a := capSubsetRoot (retainedDarts B) r
  let k := returnTime σ⁻¹ S a
  have hstep : ∀ i, i < k → ((σ⁻¹ : Perm (Dart n))^[i] r).1 ∉ A := by
    intro i hi
    by_cases hz : i = 0
    · subst i; exact hr
    · intro hm
      have hc : σ.SameCycle r ((σ⁻¹ : Perm (Dart n))^[i] r) := by
        rw [← Perm.sameCycle_inv]
        exact (permGraph_reachable_iff _ _ _).mp (permGraph_iterate σ⁻¹ r i)
      have hb : ((σ⁻¹ : Perm (Dart n))^[i] r).1 ∈ B :=
        (mem_componentEdges σ A r _).mpr ⟨hm, vertex_cluster_reachable σ A hc⟩
      exact returnTime_min σ⁻¹ S a (by omega) hi (Or.inl hb)
  have hit : ∀ i, i ≤ k → ((boundaryPerm σ A)⁻¹ : Perm (Dart n))^[i] r =
      (σ⁻¹ : Perm (Dart n))^[i] r := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), boundary_inverse_deleted σ A _ (hstep i (by omega))]
      exact (Function.iterate_succ_apply' (σ⁻¹ : Perm (Dart n)) i r).symm
  have heq : (capSubsetPred (retainedDarts B) r
      (fun h => hr (componentEdges_subset σ A r h)) σ hf).val =
        ((boundaryPerm σ A)⁻¹ : Perm (Dart n))^[k] r := by
    rw [hit k le_rfl]
    change ((returnPerm σ S)⁻¹ a).val = _
    rw [← returnPerm_inv, returnPerm_apply]
    rfl
  rw [heq]
  exact (permGraph_reachable_iff _ _ _).mp (permGraph_iterate _ _ _)

#print axioms component_cap_predecessor_cycle
end CriticalFK.P73
