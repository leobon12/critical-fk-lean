import CriticalFK.P73BridgeReinsert
import CriticalFK.P73CapEncoding

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+}

abbrev PointedComponent (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :=
  {x : Dart n // (clusterGraph σ A).Reachable a x}

theorem component_rotation_mem (σ : Rotation n) (A : Finset (Edge n)) (a x : Dart n) :
    (clusterGraph σ A).Reachable a (σ x) ↔ (clusterGraph σ A).Reachable a x :=
  ⟨fun h => h.trans (cluster_rotate σ A x).symm, fun h => h.trans (cluster_rotate σ A x)⟩

def pointedRotation (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :
    Perm (PointedComponent σ A a) := σ.subtypePerm (component_rotation_mem σ A a)

theorem component_partialFlip_mem (σ : Rotation n) (A : Finset (Edge n)) (a x : Dart n) :
    (clusterGraph σ A).Reachable a (partialFlip A x) ↔ (clusterGraph σ A).Reachable a x := by
  rw [partialFlip_apply]
  split_ifs with hx
  · exact ⟨fun h => h.trans (cluster_flip σ A x hx).symm,
      fun h => h.trans (cluster_flip σ A x hx)⟩
  · rfl

def pointedFlip (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n) :
    Perm (PointedComponent σ A a) := (partialFlip A).subtypePerm (component_partialFlip_mem σ A a)

def cappedSubsetEquiv (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (B : Finset (Edge n))
    (hB : ∀ x : Dart n, x.1 ∈ B ↔ x ≠ a ∧ (clusterGraph σ A).Reachable a x) :
    retainedDarts B ⊕ Unit ≃ PointedComponent σ A a :=
  Equiv.ofBijective (fun z => match z with
    | .inl x => ⟨x.val, ((hB x.val).mp x.property).2⟩
    | .inr _ => ⟨a, .rfl⟩) ⟨by
      rintro (x | u) (y | v) h
      · apply congrArg Sum.inl
        apply Subtype.ext
        exact congrArg (fun z : PointedComponent σ A a => z.val) h
      · exact (((hB x.val).mp x.property).1 (congrArg Subtype.val h)).elim
      · exact (((hB y.val).mp y.property).1 (congrArg Subtype.val h).symm).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _), by
      rintro ⟨x, hx⟩
      by_cases he : x = a
      · exact ⟨.inr (), Subtype.ext he.symm⟩
      · exact ⟨.inl ⟨x, (hB x).mpr ⟨he, hx⟩⟩, rfl⟩⟩

theorem cappedSubset_flip (σ : Rotation n) (A : Finset (Edge n)) (a : Dart n)
    (ha : a.1 ∉ A) (B : Finset (Edge n)) (hBA : B ⊆ A)
    (hB : ∀ x : Dart n, x.1 ∈ B ↔ x ≠ a ∧ (clusterGraph σ A).Reachable a x) :
    Function.Semiconj (cappedSubsetEquiv σ A a B hB)
      (sumCongr (submapFlip B) (Equiv.refl Unit)) (pointedFlip σ A a) := by
  rintro (x | u)
  · apply Subtype.ext
    change edgeFlip n x.val = partialFlip A x.val
    rw [partialFlip_apply, if_pos (hBA x.property)]
  · apply Subtype.ext
    change a = partialFlip A a
    rw [partialFlip_apply, if_neg ha]

theorem empty_pointed_encoding (T : Decorated n) (a : Dart n)
    (ha : a.1 = (root n).1)
    (hs : ¬ (clusterGraph T.1.val (bridgeRetained n)).Reachable a (edgeFlip n a))
    (he : ¬ (componentEdges T.1.val (bridgeRetained n) a).Nonempty)
    (hc : a.1 ∉ T.2) :
    Nonempty (CapEncoding pointDisk (pointedRotation T.1.val (bridgeRetained n) a)
      (pointedFlip T.1.val (bridgeRetained n) a) (fun x => x.val.1 ∈ T.2) ⟨a, .rfl⟩) := by
  have hall : ∀ x : PointedComponent T.1.val (bridgeRetained n) a, x.val = a := by
    intro x
    by_contra hx
    exact he ⟨x.val.1, (bridge_component_membership T.1.val a ha hs x.val).mpr ⟨hx, x.property⟩⟩
  have hf : T.1.val a = a := hall ⟨T.1.val a, cluster_rotate _ _ _⟩
  let e : CapDart pointDisk ≃ PointedComponent T.1.val (bridgeRetained n) a :=
    Equiv.ofBijective (fun _ => ⟨a, .rfl⟩) ⟨by
      rintro (x | u) (y | v) h
      · exact Fin.elim0 x
      · exact Fin.elim0 x
      · exact Fin.elim0 y
      · exact congrArg Sum.inr (Subsingleton.elim _ _), by
      intro x
      exact ⟨.inr (), Subtype.ext (hall x).symm⟩⟩
  refine ⟨⟨e, ?_, ?_, ?_, rfl⟩⟩
  · intro x
    apply Subtype.ext
    exact hf.symm
  · intro x
    apply Subtype.ext
    change a = partialFlip (bridgeRetained n) a
    rw [partialFlip_apply, if_neg (by simp [ha])]
  · rintro (x | u)
    · exact Fin.elim0 x
    · exact iff_of_false id hc

#print axioms empty_pointed_encoding
end CriticalFK.P73
