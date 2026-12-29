import CriticalFK.P73PointedComponent

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+} {p : ℕ} {T : Decorated n}

theorem bridge_component_encoding (h : IsDisk p T)
    (hn : faceOf T.1 (edgeFlip n (root n)) = faceOf T.1 (root n))
    (a : Dart n) (ha : a.1 = (root n).1)
    (hs : ¬ (clusterGraph T.1.val (bridgeRetained n)).Reachable a (edgeFlip n a))
    (hb : faceOf T.1 a = faceOf T.1 (root n)) :
    ∃ q : ℕ, ∃ D : Disk q,
      Nonempty (CapEncoding D (pointedRotation T.1.val (bridgeRetained n) a)
        (pointedFlip T.1.val (bridgeRetained n) a) (fun x => x.val.1 ∈ T.2) ⟨a, .rfl⟩) := by
  have hcx : a.1 ∉ T.2 := fun hc => crossed_not_boundary h hc hb
  by_cases he : (componentEdges T.1.val (bridgeRetained n) a).Nonempty
  · let A := bridgeRetained n
    let r := boundaryEntry T.1.val A a he
    have har := boundaryEntry_reachable T.1.val A a he
    have hr : r.val = T.1.val.symm a := bridge_boundaryEntry T.1.val a ha hs he
    have hrf : faceOf T.1 r.val = faceOf T.1 (root n) :=
      (cycle_invariant (bridgeCutPerm T.1.val) (faceOf T.1) (bridgeCutPerm_face T.1 hn)
        (boundaryEntry_cycle T.1.val A a he)).symm.trans hb
    let B := componentEdges T.1.val A r.val
    let rr := componentRoot T.1.val A r
    let C := componentDecoration T A r
    have hC := bridge_component_isDisk h hn r hrf
    let D := diskOfDecorated C hC
    obtain ⟨eN⟩ := cap_diskOfDecorated C hC
    have hEq : componentEdges T.1.val A a = B := componentEdges_eq_of_reachable _ _ har
    have hB : ∀ x : Dart n, x.1 ∈ B ↔ x ≠ a ∧ (clusterGraph T.1.val A).Reachable a x := by
      intro x
      rw [← hEq]
      exact bridge_component_membership T.1.val a ha hs x
    let eB := cappedSubsetEquiv T.1.val A a B hB
    let eD := sumCongr (componentDart T A r) (Equiv.refl Unit)
    let eR := eD.trans eB
    have hrotB : Function.Semiconj eB (pointInsert (submapRotation T.1.val B) rr)
        (pointedRotation T.1.val A a) := by
      have hh : ∀ (B' : Finset (Edge n)), componentEdges T.1.val A a = B' →
          ∀ r' : retainedDarts B', r'.val = T.1.val.symm a →
          Function.Semiconj (Sum.elim Subtype.val (fun _ : Unit => a))
            (pointInsert (submapRotation T.1.val B') r') T.1.val := by
        intro B' hB' r' hr'
        subst B'
        exact bridge_reinsert_rotation T.1.val a ha hs r' hr'
      have hh' := hh B hEq rr hr
      intro x
      apply Subtype.ext
      have heval : ∀ z, (eB z).val = Sum.elim Subtype.val (fun _ : Unit => a) z := by
        rintro (z | u) <;> rfl
      change (eB (pointInsert (submapRotation T.1.val B) rr x)).val = T.1.val (eB x).val
      rw [heval, heval]
      exact hh' x
    have hrotD : Function.Semiconj eD (pointInsert C.1.val (root _))
        (pointInsert (submapRotation T.1.val B) rr) :=
      pointInsert_congr _ _ (componentDart T A r) (normalizedRotation_congr _ _ _)
        _ _ (submapDartEquiv_root _ _)
    have hflipD : Function.Semiconj eD (sumCongr (edgeFlip _) (Equiv.refl Unit))
        (sumCongr (submapFlip B) (Equiv.refl Unit)) := by
      rintro (x | u)
      · exact congrArg Sum.inl (submapDartEquiv_flip B rr x)
      · rfl
    have hflipB := cappedSubset_flip T.1.val A a (by simp [A, ha]) B
      (componentEdges_subset _ _ _) hB
    have hcrossR : ∀ x, capPredicate (fun d => d.1 ∈ C.2) x ↔ (eR x).val.1 ∈ T.2 := by
      rintro (x | u)
      · exact normalized_crossed T B rr (componentEdges_connected T.1.val A r.val) x
      · exact iff_of_false id hcx
    refine ⟨_, D, ⟨⟨eN.e.trans eR, ?_, ?_, ?_, ?_⟩⟩⟩
    · intro x
      change eR (eN.e (capRotation D x)) = _
      rw [eN.rotation]
      change eB (eD (pointInsert C.1.val (root _) (eN.e x))) = _
      rw [hrotD, hrotB]
      rfl
    · intro x
      change eR (eN.e (capFlip D x)) = _
      rw [eN.flip]
      change eB (eD (sumCongr (edgeFlip _) (Equiv.refl Unit) (eN.e x))) = _
      rw [hflipD, hflipB]
      rfl
    · intro x
      exact (eN.crossed x).trans (hcrossR (eN.e x))
    · change eR (eN.e (.inr ())) = _
      rw [eN.root]
      rfl
  · exact ⟨0, pointDisk, empty_pointed_encoding T a ha hs he hcx⟩

#print axioms bridge_component_encoding
end CriticalFK.P73
