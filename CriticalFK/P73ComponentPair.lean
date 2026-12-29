import CriticalFK.P73BridgeComponentEncoding
import CriticalFK.P73BridgeAssemblyLoops

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+}

def componentPair (σ : Rotation n) (A : Finset (Edge n))
    (a b : Dart n) (hs : ¬ (clusterGraph σ A).Reachable a b)
    (hc : ∀ x, (clusterGraph σ A).Reachable a x ∨ (clusterGraph σ A).Reachable b x) :
    PointedComponent σ A a ⊕ PointedComponent σ A b ≃ Dart n :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) ⟨by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change x.val = y.val at h
      exact (hs (x.property.trans (h.symm ▸ y.property.symm))).elim
    · change x.val = y.val at h
      exact (hs (y.property.trans (h ▸ x.property.symm))).elim
    · exact congrArg Sum.inr (Subtype.ext h), by
    intro x
    rcases hc x with ha | hb
    · exact ⟨.inl ⟨x, ha⟩, rfl⟩
    · exact ⟨.inr ⟨x, hb⟩, rfl⟩⟩

theorem componentPair_rotation (σ : Rotation n) (A : Finset (Edge n))
    (a b : Dart n) (hs : ¬ (clusterGraph σ A).Reachable a b) (hc) :
    Function.Semiconj (componentPair σ A a b hs hc)
      (sumCongr (pointedRotation σ A a) (pointedRotation σ A b)) σ := by
  rintro (x | x) <;> rfl

theorem componentPair_flip (σ : Rotation n) (A : Finset (Edge n))
    (a b : Dart n) (hs : ¬ (clusterGraph σ A).Reachable a b) (hc) :
    Function.Semiconj (componentPair σ A a b hs hc)
      (sumCongr (pointedFlip σ A a) (pointedFlip σ A b)) (partialFlip A) := by
  rintro (x | x) <;> rfl

theorem flip_bridge_partial (x : Dart n) :
    edgeFlip n x = partialFlip (bridgeRetained n)
      (@swap (Dart n) (Classical.decEq _) (edgeFlip n (root n)) (root n) x) := by
  letI : DecidableEq (Dart n) := Classical.decEq _
  by_cases hx : x = root n
  · subst x
    simp [partialFlip_apply, P70.edgeFlip_apply]
  by_cases hy : x = edgeFlip n (root n)
  · subst x
    simp [partialFlip_apply, edgeFlip_involutive']
  have hm : x.1 ∈ bridgeRetained n := by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    intro hh
    exact (edge_dart_cases (root n) x hh).elim hx hy
  rw [swap_apply_of_ne_of_ne hy hx, partialFlip_apply, if_pos hm]

/-- Transport of a map encoding from its inverse dart equivalence. -/
def encOfRotation {α : Type} (T : Decorated n) (σ φ : Perm α) (P : α → Prop)
    (r : α) (e : α ≃ Dart n)
    (hv : Function.Semiconj e σ T.1.val)
    (hf : Function.Semiconj e φ (edgeFlip n))
    (hc : ∀ x, P x ↔ (e x).1 ∈ T.2) (hr : e r = root n) :
    P72.Enc T φ (σ⁻¹ * φ) P r where
  e := e.symm
  flip x := by
    apply e.injective
    rw [apply_symm_apply, hf, apply_symm_apply]
  face x := by
    apply e.injective
    rw [apply_symm_apply]
    change faceRotation T.1.val x = e (σ.symm (φ (e.symm x)))
    apply T.1.val.injective
    rw [P72.rot_face, ← hv, apply_symm_apply, hf, apply_symm_apply]
  crossed x := by simpa only [apply_symm_apply] using (hc (e.symm x)).symm
  root := e.symm_apply_eq.mpr hr.symm

#print axioms encOfRotation
end CriticalFK.P73
