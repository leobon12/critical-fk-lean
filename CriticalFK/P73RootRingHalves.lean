import CriticalFK.P73RootRingRed
import CriticalFK.P73FaceRingUnique

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+} {p k l : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)
  (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
  (H : RootRing T L c k l) (hk : 0 < k) (hlc : l = loopBaseCount h c L false)

include h hc hb hL hlc in
theorem RootRing.red_encoding :
    ∃ (a : Dart n) (E : Disk l)
      (e : DiskDart E ≃ retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ a)),
      (¬ (clusterGraph T.1.val (loopEdgeSet T L)ᶜ).Reachable (root n) a) ∧
      Iso (dA E) (dP E) (diskCrossed E)
        (submapFlip (componentEdges T.1.val (loopEdgeSet T L)ᶜ a))
        (submapBoundary T.1.val (componentEdges T.1.val (loopEdgeSet T L)ᶜ a))
        (fun x => x.val.1 ∈ T.2) e ∧
      ∀ (_ : 0 < l) m, ∃ d, boundaryDart E m = some d ∧
        componentDartInclusion T.1.val (loopEdgeSet T L)ᶜ a (e d) =
          H.G.p^[m] (H.G.p⁻¹ (H.G.r ⟨0,by omega⟩)) := by
  have hb0 := hb (root n) (by simp [faceDarts])
  rcases Nat.eq_zero_or_pos l with hz | hl
  · cases hz
    obtain ⟨x,hx,hcx⟩ := blue_crossed_exists hc L
    let a := edgeFlip n x.val
    have ha : rootCutLabel T L c a = .inr false := by
      have hm := (inTriangleLoop_flip T L x.val).mpr ⟨x.property,hx⟩
      rw [rootCutLabel_ring T L c a ((mem_loopFaceSet _ _ _).mpr ⟨_,rfl,hm⟩)]
      have hh := crossedFlip_color hc x
      simpa only [crossedFlip_apply,hcx,Bool.not_true] using congrArg Sum.inr hh
    have he := red_zero_empty h hc hb L hL hlc.symm a ha
    letI : IsEmpty (retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ a)) :=
      ⟨fun x => he ⟨x.val.1,x.property⟩⟩
    letI : IsEmpty (DiskDart pointDisk) := inferInstanceAs (IsEmpty (Fin 0))
    let e : DiskDart pointDisk ≃ retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ a) :=
      Equiv.equivOfIsEmpty _ _
    refine ⟨a,pointDisk,e,?_,⟨fun x => Fin.elim0 x,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩,?_⟩
    · rw [← rootCut_reachable_iff h hc hb0 L hL]
      exact root_cut_sides_distinct h hc hb0 L hL _ _ (rootCutLabel_boundary h L c _ rfl) ha
    · intro hl
      omega
  · let r := H.G.p⁻¹ (H.G.r ⟨0,by omega⟩)
    obtain ⟨ha,hr⟩ := H.red_retained h hc hb L hk hl
    have hs : ¬ (clusterGraph T.1.val (loopEdgeSet T L)ᶜ).Reachable (root n) r.val := by
      rw [← rootCut_reachable_iff h hc hb0 L hL]
      exact root_cut_sides_distinct h hc hb0 L hL _ _ (rootCutLabel_boundary h L c _ rfl) hr
    obtain ⟨E,e,he,hbd⟩ := red_full_component_encoding h hc hb L hL r hr ha
    subst l
    refine ⟨r.val,E,e,hs,he,?_⟩
    intro _ m
    obtain ⟨d,hd,hde⟩ := hbd m
    refine ⟨d,hd,?_⟩
    change _ = H.G.p^[m] r
    rw [H.p]
    exact hde

include h hc hb hL hlc in
theorem RootRing.outer_encoding :
    ∃ q : ℕ, ∃ (D : Disk q) (E : Disk l) (hle : k ≤ q+1)
      (f : FaceOuter D E ≃ retainedDarts (loopEdgeSet T L)ᶜ),
      Iso (faceOuterFlip D E) (faceOuterPerm D E k) (faceOuterCrossed D E)
        H.G.a H.G.p (fun x => x.val.1 ∈ T.2) f ∧
      (f (.inl (.inl (.inr ())))).val = root n ∧
      (∀ m, f (.inl ((chordFace D k)^[m] (.inr ()))) = H.G.p^[m] (H.G.base ⟨0,by omega⟩)) ∧
      (∀ (_ : 0 < l) m, ∃ d, boundaryDart E m = some d ∧
        f (.inr d) = H.G.p^[m] (H.G.p⁻¹ (H.G.r ⟨0,by omega⟩))) := by
  obtain ⟨q,D,hle,eB,hB,hr⟩ := H.blue_encoding h hc hb L hL hk
  obtain ⟨a,E,eR,hs,hR,hbd⟩ := H.red_encoding h hc hb L hL hk hlc
  have hcov := two_components_dichotomy T.1.val (loopEdgeSet T L)ᶜ (loop_separates_disk h L) (root n) a hs
  let e := retainedComponents T.1.val (loopEdgeSet T L)ᶜ (root n) a hs hcov
  let f := (sumCongr eB eR).trans e
  have hf : Iso (faceOuterFlip D E) (faceOuterPerm D E k) (faceOuterCrossed D E)
      H.G.a H.G.p (fun x => x.val.1 ∈ T.2) f := by
    refine ⟨?_,?_,?_⟩
    · rintro (x | x)
      · change e (.inl (eB (chordFlip D x))) = _
        rw [hB.flip, H.a]
        exact retainedComponents_flip _ _ _ _ hs hcov (.inl (eB x))
      · change e (.inr (eR (dA E x))) = _
        rw [hR.flip, H.a]
        exact retainedComponents_flip _ _ _ _ hs hcov (.inr (eR x))
    · rintro (x | x)
      · change e (.inl (eB (chordFace D k x))) = _
        rw [hB.face, H.p]
        exact retainedComponents_boundary _ _ _ _ hs hcov (.inl (eB x))
      · change e (.inr (eR (dP E x))) = _
        rw [hR.face, H.p]
        exact retainedComponents_boundary _ _ _ _ hs hcov (.inr (eR x))
    · rintro (x | x)
      · exact hB.cross x
      · exact hR.cross x
  refine ⟨q,D,E,hle,f,hf,hr,?_,hbd⟩
  have htip : f (.inl (.inr ())) = H.G.base ⟨0,by omega⟩ := by
    apply Subtype.ext
    have hh := congrArg (fun x : retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)) => x.val)
      (hB.flip (.inl (.inr ())))
    rw [chordFlip_root, submapFlip_apply, hr] at hh
    exact hh.trans (H.first _ rfl).symm
  intro m
  have hm := hf.face
  have hsc : Function.Semiconj (fun x => f (.inl x)) (chordFace D k) H.G.p := fun x => hm (.inl x)
  exact (hsc.iterate_right m (.inr ())).trans (congrArg (H.G.p^[m]) htip)

#print axioms RootRing.outer_encoding
end CriticalFK.P73
