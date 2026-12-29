import CriticalFK.P491RunLoops
import CriticalFK.P491ChildTrace

/-! The flags of a central loop are precisely the darts of its discovered ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST1 P70 P84

lemma firstFlag_dart {D : S08.Filling} (H : Frame D)
    {a : DiskDart D.2} (ha : diskCrossed D.2 a) {t : Flag (ST4.size H.cap.index)}
    (ht : H.cap.darts (.inl t) = .inl (.inl a)) :
    firstFlag (representative H.cap.sample.1) t ↔ diskCrossed D.2 (diskNext D.2 a) := by
  have hn := cap_inner_next H (inner_of_crossed ha) (.inl t) ht
  have hc := H.exact.2.2.2.1 (tutteNext (representative H.cap.sample.1) (.inl t))
  rw [hn] at hc
  change (∃ u, tutteNext (representative H.cap.sample.1) (.inl t) = .inl u) ↔
    diskCrossed D.2 (diskNext D.2 a) at hc
  rw [← hc]
  by_cases h : firstFlag (representative H.cap.sample.1) t
  · rw [tutteNext_first _ _ h]; simp [h]
  · rw [tutteNext_second _ _ h]; simp [h]

section Face
variable {D E B : S08.Filling} {w : List Bool}
  {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
  (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
    (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)

include he in
lemma face_next_injective : Function.Injective (I01.faceNext D.2 E.2 w) := by
  intro a b hab
  apply e.injective
  apply (dP B.2).injective
  simpa only [dP_apply, ← he.2.1] using congrArg e hab

include he in
lemma face_base_some (i : Fin w.length) : ∃ b, I01.faceBase D.2 E.2 w i = some b := by
  by_contra h
  have hn : I01.faceBase D.2 E.2 w i = none := by
    cases hh : I01.faceBase D.2 E.2 w i with
    | none => rfl
    | some a => exact (h ⟨a,hh⟩).elim
  have hx := face_next_injective he (a₁ := .inr (i,w[i])) (a₂ := .inr (i,!w[i])) (by
    simp only [I01.faceNext, ite_true, Bool.not_eq_self, ite_false, hn, Option.getD_none])
  have hb := congrArg (fun a : I01.FaceDart D.2 E.2 w.length =>
    match a with | .inl _ => false | .inr x => x.2) hx
  cases hw : w[i] <;> simp [hw] at hb

lemma face_base_uncrossed {i : Fin w.length} {a : I01.FaceDart D.2 E.2 w.length}
    (ha : I01.faceBase D.2 E.2 w i = some a) : ¬ I01.faceCrossed D.2 E.2 a := by
  unfold I01.faceBase at ha
  dsimp only at ha
  split_ifs at ha
  · cases ha; exact id
  · obtain ⟨b,hb,hba⟩ := Option.map_eq_some_iff.mp ha
    subst a
    exact fun h => inner_not_boundary (inner_of_crossed h) _ hb
  · obtain ⟨b,hb,hba⟩ := Option.map_eq_some_iff.mp ha
    subst a
    exact fun h => inner_not_boundary (inner_of_crossed h) _ hb

include he in
lemma face_next_crossed (i : Fin w.length) (b : Bool) :
    I01.faceCrossed D.2 E.2 (I01.faceNext D.2 E.2 w (.inr (i,b))) ↔ b = w[i] := by
  by_cases hb : b = w[i]
  · simp only [I01.faceNext, hb, ite_true, I01.faceCrossed]
  · obtain ⟨a,ha⟩ := face_base_some he i
    simp only [I01.faceNext, ite_eq_right hb, ha, Option.getD_some]
    exact iff_of_false (face_base_uncrossed ha) hb

lemma face_loop_fiber (k : Fin w.length)
    (a : {a : DiskDart B.2 // diskCrossed B.2 a})
    (ha : (Quot.mk _ a : DiskLoops B.2) =
      Quot.mk _ ⟨e (.inr (k,true)), ring_crossed he k true⟩) :
    ∃ i b, a.val = e (.inr (i,b)) := by
  obtain ⟨x,hx⟩ := e.surjective a.val
  have hc := (he.2.2.1 x).mpr (hx.symm ▸ a.property)
  rcases x with ((b | b) | b) | ⟨i,b⟩
  · have hm : (face_left_embedding he).loopMap (Quot.mk _ ⟨b,hc⟩) = Quot.mk _ a :=
      congrArg (Quot.mk _) (Subtype.ext hx)
    exact (loopMap_avoids (face_left_embedding he) _ (ring_crossed he k true)
      (by intro c h; have h' := e.injective h; cases h') _ (hm.trans ha)).elim
  · have hm : (face_right_embedding he).loopMap (Quot.mk _ ⟨b,hc⟩) = Quot.mk _ a :=
      congrArg (Quot.mk _) (Subtype.ext hx)
    exact (loopMap_avoids (face_right_embedding he) _ (ring_crossed he k true)
      (by intro c h; have h' := e.injective h; cases h') _ (hm.trans ha)).elim
  · exact hc.elim
  · exact ⟨i,b,hx.symm⟩

variable {X : S08.Filling} {f : DiskDart B.2 → DiskDart X.2}
  (hf : DiskEmbedding B X f) (H : Frame X) (k : Fin w.length)

def centralLoop : S09.SourceLoop (capSample H.cap) :=
  (capDecode H).symm (some (hf.loopMap (Quot.mk _ ⟨e (.inr (k,true)), ring_crossed he k true⟩)))

lemma centralLoop_ne_seam : centralLoop he hf H k ≠ capLoop H.cap := by
  intro h
  have hh := congrArg (capDecode H) h
  simp only [centralLoop, Equiv.apply_symm_apply, capDecode_seam] at hh
  cases hh

lemma centralLoop_flag {t : Flag (ST4.size H.cap.index)} {i : Fin w.length} {b : Bool}
    (ht : H.cap.darts (.inl t) = .inl (.inl (f (e (.inr (i,b)))))) :
    comp (representative H.cap.sample.1) t = centralLoop he hf H k := by
  apply (capDecode H).injective
  rw [capDecode_inner H t _ ((hf.cross _).mp (ring_crossed he i b)) ht]
  change some (hf.loopMap (Quot.mk _ ⟨e (.inr (i,b)), ring_crossed he i b⟩)) = _
  rw [ring_loop_same he i k b true]
  exact (capDecode H).apply_symm_apply _ |>.symm

lemma centralLoop_flag_fiber {t : Flag (ST4.size H.cap.index)}
    (ht : comp (representative H.cap.sample.1) t = centralLoop he hf H k) :
    ∃ i b, H.cap.darts (.inl t) = .inl (.inl (f (e (.inr (i,b))))) := by
  obtain ⟨a,ha,hta⟩ := flag_inner H (t := t) (ht ▸ centralLoop_ne_seam he hf H k)
  have hc := congrArg (capDecode H) ht
  rw [capDecode_inner H t a ha hta] at hc
  rw [centralLoop, Equiv.apply_symm_apply] at hc
  change some (Quot.mk _ ⟨a,ha⟩) = some (hf.loopMap _) at hc
  obtain ⟨c,hca,hcq⟩ := hf.loopMap_fiber _ ⟨a,ha⟩ (Option.some.inj hc).symm
  obtain ⟨i,b,hc⟩ := face_loop_fiber he k c hcq
  exact ⟨i,b,hta.trans (congrArg (Sum.inl ∘ Sum.inl) (hca.trans (congrArg f hc)))⟩

include he hf in
lemma centralLoop_first {t : Flag (ST4.size H.cap.index)} {i : Fin w.length} {b : Bool}
    (ht : H.cap.darts (.inl t) = .inl (.inl (f (e (.inr (i,b)))))) :
    firstFlag (representative H.cap.sample.1) t ↔ b = w[i] := by
  rw [firstFlag_dart H ((hf.cross _).mp (ring_crossed he i b)) ht,
    ← hf.next _ (inner_of_crossed (ring_crossed he i b)), ← he.2.1,
    ← hf.cross, ← he.2.2.1]
  exact face_next_crossed he i b

end Face
end CriticalFK.P491
