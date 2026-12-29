import CriticalFK.P491AttachEmbedding
import CriticalFK.P491Cells

/-! Canonical injection of every interface of a piece into the parent. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 ST1 S03 P84

def capDecode {D : S08.Filling} (F : Frame D) :
    S09.SourceLoop (capSample F.cap) ≃ Option (DiskLoops D.2) :=
  (cap_loop_equiv F.cap F.exact).choose

lemma capDecode_inner {D : S08.Filling} (F : Frame D) (t : Flag (ST4.size F.cap.index))
    (a : DiskDart D.2) (ha : diskCrossed D.2 a)
    (ht : F.cap.darts (.inl t) = .inl (.inl a)) :
    capDecode F (comp (representative F.cap.sample.1) t) = some (Quot.mk _ ⟨a, ha⟩) :=
  (cap_loop_equiv F.cap F.exact).choose_spec.1 t a ha ht

lemma capDecode_ring {D : S08.Filling} (F : Frame D) (t : Flag (ST4.size F.cap.index))
    (i : Fin (D.1 + 0)) (b : Bool) (ht : F.cap.darts (.inl t) = .inr (i, b)) :
    capDecode F (comp (representative F.cap.sample.1) t) = none :=
  (cap_loop_equiv F.cap F.exact).choose_spec.2 t i b ht

lemma capDecode_seam {D : S08.Filling} (F : Frame D) : capDecode F (capLoop F.cap) = none := by
  obtain ⟨i, hi, ha⟩ := F.exact.2.2.2.2
  exact capDecode_ring F F.cap.anchor i true ha

lemma capDecode_eq_none {D : S08.Filling} (F : Frame D) (i : S09.SourceLoop (capSample F.cap)) :
    capDecode F i = none ↔ i = capLoop F.cap := by
  rw [← capDecode_seam F, (capDecode F).injective.eq_iff]

def childLoop {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) :
    S09.SourceLoop (capSample F.cap) → S09.SourceLoop (capSample H.cap) :=
  fun i => (capDecode H).symm ((capDecode F i).map hP.loopMap)

lemma childLoop_decode {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) (i : S09.SourceLoop (capSample F.cap)) :
    capDecode H (childLoop P hP F H i) = (capDecode F i).map hP.loopMap :=
  (capDecode H).apply_symm_apply _

lemma childLoop_injective {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) : Function.Injective (childLoop P hP F H) := by
  intro i j hij
  have he := congrArg (capDecode H) hij
  rw [childLoop_decode, childLoop_decode] at he
  apply (capDecode F).injective
  cases hi : capDecode F i <;> cases hj : capDecode F j <;>
    simp only [hi, hj, Option.map_none, Option.map_some] at he ⊢
  · cases he
  · cases he
  · exact congrArg some (hP.loopMap_injective (Option.some.inj he))

lemma childLoop_seam {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) :
    childLoop P hP F H (capLoop F.cap) = capLoop H.cap := by
  apply (capDecode H).injective
  rw [childLoop_decode, capDecode_seam, capDecode_seam, Option.map_none]

lemma childLoop_ne_seam {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) {i : S09.SourceLoop (capSample F.cap)}
    (hi : i ≠ capLoop F.cap) : childLoop P hP F H i ≠ capLoop H.cap := by
  rw [← childLoop_seam P hP F H]
  exact fun h => hi (childLoop_injective P hP F H h)

lemma childLoop_flag {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) {t : Flag (ST4.size F.cap.index)}
    {t' : Flag (ST4.size H.cap.index)} (htt : SameFlag H.cap P F.cap t t') :
    childLoop P hP F H (comp (representative F.cap.sample.1) t) =
      comp (representative H.cap.sample.1) t' := by
  obtain ⟨a, ha, ha'⟩ := htt
  have hc : diskCrossed P.filling.2 a := by
    have h := (F.exact.2.2.2.1 (.inl t)).mp ⟨t, rfl⟩
    rwa [ha] at h
  apply (capDecode H).injective
  rw [childLoop_decode, capDecode_inner F t a hc ha,
    capDecode_inner H t' (P.dart a) ((hP.cross a).mp hc) ha', Option.map_some]
  rfl

lemma childLoop_flag_preimage {D : S08.Filling} (P : Piece D)
    (hP : DiskEmbedding P.filling D P.dart) (F : Frame P.filling) (H : Frame D)
    {i : S09.SourceLoop (capSample F.cap)} (hi : i ≠ capLoop F.cap)
    {t' : Flag (ST4.size H.cap.index)}
    (ht' : comp (representative H.cap.sample.1) t' = childLoop P hP F H i) :
    ∃ t, comp (representative F.cap.sample.1) t = i ∧ SameFlag H.cap P F.cap t t' := by
  have hne : capDecode F i ≠ none := fun h => hi ((capDecode_eq_none F i).mp h)
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hne
  have he : capDecode H (comp (representative H.cap.sample.1) t') = some (hP.loopMap l) := by
    rw [ht', childLoop_decode, hl, Option.map_some]
  rcases hb : H.cap.darts (.inl t') with (b | b) | ⟨r, bit⟩
  · have hbc : diskCrossed D.2 b := by
      have h := (H.exact.2.2.2.1 (.inl t')).mp ⟨t', rfl⟩
      rwa [hb] at h
    rw [capDecode_inner H t' b hbc hb] at he
    obtain ⟨c, hc, hcl⟩ := hP.loopMap_fiber l ⟨b, hbc⟩ (Option.some.inj he).symm
    obtain ⟨t, ht⟩ := (F.exact.2.2.2.1 (F.cap.darts.symm (.inl (.inl c.val)))).mpr
      (by simpa only [Equiv.apply_symm_apply, ringCrossed] using c.property)
    have ht : F.cap.darts (.inl t) = .inl (.inl c.val) := by
      rw [← ht, Equiv.apply_symm_apply]
    refine ⟨t, (capDecode F).injective ?_, c.val, ht, ?_⟩
    · rw [capDecode_inner F t c.val c.property ht, hcl, hl]
    · change b = P.dart c.val at hc
      rwa [hc] at hb
  · exact Fin.elim0 b
  · rw [capDecode_ring H t' r bit hb] at he
    cases he

end CriticalFK.P491
