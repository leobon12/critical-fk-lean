import CriticalFK.P1283Lift

/-! A represented ring assembly lifts to two embedded children, including
the prescribed point anchors and the survivor's active reroot. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1283
open I01 S03 P506

theorem faceLifting_of : FaceLifting := by
  intro n M k q D E T s runs hface hgeom
  obtain ⟨hk,hsum,hper,e,hflip,hnext,hcross,hroot,_⟩ := hface
  have hw : 0 < (runWord s runs).length := by
    have := (P503.runWord_counts s runs).1
    omega
  let i : Fin (runWord s runs).length := ⟨0,hw⟩
  have hc : diskCrossed T.filling.2
      (e.symm (.inr (i,(runWord s runs)[i]))) := by
    apply (hcross _).mpr
    simp only [Equiv.apply_symm_apply,faceCrossed]
  obtain ⟨da,hda⟩ := (hgeom.crossed _).mp hc
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hroot
  have ha' : boundaryDart T.filling.2 0 = some (e.symm (.inl (.inr false))) := by
    simpa only [← he,Equiv.symm_apply_apply] using ha
  obtain ⟨ea,hea⟩ := boundary_anchor T hgeom ha'
  refine ⟨(fun a => T.dart (e.symm (.inl (.inl (.inl a))))),
    (fun a => T.dart (e.symm (.inl (.inl (.inr a))))),da,ea,?_,?_,
    hk,hsum,hper,e.symm,?_,(fun _ => rfl),(fun _ => rfl),rfl,rfl,
    (fun _ => hea),i,da,hda,(fun _ => rfl)⟩
  · intro x y h
    exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (e.symm.injective (hgeom.injective h))))
  · intro x y h
    exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (e.symm.injective (hgeom.injective h))))
  · exact active_inverse T _ _ _ _ e hflip hnext hcross hroot

theorem Gap3_of : CriticalFK.P506.Gap3 :=
  Gap3_plan faceLifting_of rerootLifting_of

#print axioms Gap3_of

end CriticalFK.P1283
