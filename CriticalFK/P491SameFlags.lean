import CriticalFK.P491ChildLoops

/-! A piece preserves the two neighbours of every interior interface flag. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open S48 ST1 S03 P70 P84

lemma cap_flag {D : S08.Filling} (F : Frame D) (a : DiskDart D.2)
    (ha : diskCrossed D.2 a) : ∃ t, F.cap.darts (.inl t) = .inl (.inl a) := by
  obtain ⟨t, ht⟩ := (F.exact.2.2.2.1 (F.cap.darts.symm (.inl (.inl a)))).mpr
    (by simpa only [Equiv.apply_symm_apply, ringCrossed] using ha)
  exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩

lemma flag_inner {D : S08.Filling} (F : Frame D) {t : Flag (ST4.size F.cap.index)}
    (ht : comp (representative F.cap.sample.1) t ≠ capLoop F.cap) :
    ∃ a, diskCrossed D.2 a ∧ F.cap.darts (.inl t) = .inl (.inl a) := by
  rcases he : F.cap.darts (.inl t) with (a | a) | ⟨i, b⟩
  · refine ⟨a, ?_, rfl⟩
    have hc := (F.exact.2.2.2.1 (.inl t)).mp ⟨t, rfl⟩
    rwa [he] at hc
  · exact Fin.elim0 a
  · exact (ht ((capDecode_eq_none F _).mp (capDecode_ring F t i b he))).elim

lemma cap_inner_next {D : S08.Filling} (F : Frame D) {a : DiskDart D.2}
    (ha : InnerDart D.2 a) (u : TutteSide (representative F.cap.sample.1))
    (hu : F.cap.darts u = .inl (.inl a)) :
    F.cap.darts (tutteNext (representative F.cap.sample.1) u) =
      .inl (.inl (diskNext D.2 a)) := by
  rw [F.exact.2.2.1, hu]
  have hn : ¬ ∃ i, ringBase (I01.capWord D.1) D.2 pointDisk i = some (.inl (.inl a)) := by
    rintro ⟨i, hi⟩
    simp only [ringBase, I01.capWord, ite_true] at hi
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hi
    obtain rfl := Sum.inl.inj (Sum.inl.inj he)
    exact inner_not_boundary ha _ hb
  simp only [ringNext, dite_eq_right hn]

lemma sameFlag_exists {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D) {t : Flag (ST4.size F.cap.index)}
    (ht : comp (representative F.cap.sample.1) t ≠ capLoop F.cap) :
    ∃ t', SameFlag H.cap P F.cap t t' := by
  obtain ⟨a, ha, ht⟩ := flag_inner F ht
  obtain ⟨t', ht'⟩ := cap_flag H (P.dart a) ((hP.cross a).mp ha)
  exact ⟨t', a, ht, ht'⟩

lemma sameFlag_unique {D : S08.Filling} (P : Piece D) (F : Frame P.filling) (H : Frame D)
    {t : Flag (ST4.size F.cap.index)} {t' u' : Flag (ST4.size H.cap.index)}
    (h : SameFlag H.cap P F.cap t t') (h' : SameFlag H.cap P F.cap t u') : t' = u' := by
  obtain ⟨a, ha, hb⟩ := h
  obtain ⟨a', ha', hb'⟩ := h'
  obtain rfl := Sum.inl.inj (Sum.inl.inj (ha.symm.trans ha'))
  exact Sum.inl.inj (H.cap.darts.injective (hb.trans hb'.symm))

lemma sameFlag_first {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D)
    {t : Flag (ST4.size F.cap.index)} {t' : Flag (ST4.size H.cap.index)}
    (h : SameFlag H.cap P F.cap t t') :
    firstFlag (representative F.cap.sample.1) t ↔ firstFlag (representative H.cap.sample.1) t' := by
  obtain ⟨a, ha, ha'⟩ := h
  have hc : diskCrossed P.filling.2 a := by
    have h := (F.exact.2.2.2.1 (.inl t)).mp ⟨t, rfl⟩
    rwa [ha] at h
  have hn := cap_inner_next F (inner_of_crossed hc) (.inl t) ha
  have hn' := cap_inner_next H (hP.inner (inner_of_crossed hc)) (.inl t') ha'
  rw [← hP.next a (inner_of_crossed hc)] at hn'
  have hncr := F.exact.2.2.2.1 (tutteNext (representative F.cap.sample.1) (.inl t))
  have hncr' := H.exact.2.2.2.1 (tutteNext (representative H.cap.sample.1) (.inl t'))
  rw [hn] at hncr
  rw [hn'] at hncr'
  have he : (∃ v, tutteNext (representative F.cap.sample.1) (.inl t) = .inl v) ↔
      (∃ v, tutteNext (representative H.cap.sample.1) (.inl t') = .inl v) :=
    hncr.trans ((hP.cross _).trans hncr'.symm)
  have hfirst {n : ℕ+} (M : Decorated n) (u : Flag n) :
      (∃ v, tutteNext M (.inl u) = .inl v) ↔ firstFlag M u := by
    by_cases hu : firstFlag M u
    · rw [tutteNext_first M u hu]; simp [hu]
    · rw [tutteNext_second M u hu]; simp [hu]
  exact (hfirst _ _).symm.trans (he.trans (hfirst _ _))

lemma sameFlag_link {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D)
    {t : Flag (ST4.size F.cap.index)} {t' : Flag (ST4.size H.cap.index)}
    (h : SameFlag H.cap P F.cap t t') :
    SameFlag H.cap P F.cap (across (representative F.cap.sample.1).1.val 1 t)
      (across (representative H.cap.sample.1).1.val 1 t') := by
  obtain ⟨a, ha, ha'⟩ := h
  refine ⟨diskFlip P.filling.2 a, ?_, ?_⟩
  · exact (F.exact.2.1 (.inl t)).trans (by rw [ha]; rfl)
  · exact (H.exact.2.1 (.inl t')).trans (by rw [ha', hP.flip]; rfl)

lemma sameFlag_seam {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart)
    (F : Frame P.filling) (H : Frame D)
    {t : Flag (ST4.size F.cap.index)} {t' : Flag (ST4.size H.cap.index)}
    (h : SameFlag H.cap P F.cap t t') :
    SameFlag H.cap P F.cap (seam (representative F.cap.sample.1) t)
      (seam (representative H.cap.sample.1) t') := by
  have hf := sameFlag_first P hP F H h
  obtain ⟨a, ha, ha'⟩ := h
  have hc : diskCrossed P.filling.2 a := by
    have h := (F.exact.2.2.2.1 (.inl t)).mp ⟨t, rfl⟩
    rwa [ha] at h
  have hn := cap_inner_next F (inner_of_crossed hc) (.inl t) ha
  have hn' := cap_inner_next H (hP.inner (inner_of_crossed hc)) (.inl t') ha'
  by_cases ht : firstFlag (representative F.cap.sample.1) t
  · rw [tutteNext_first _ _ ht] at hn
    rw [tutteNext_first _ _ (hf.mp ht), ← hP.next a (inner_of_crossed hc)] at hn'
    exact ⟨diskNext P.filling.2 a, hn, hn'⟩
  · have hnn := cap_inner_next F (inner_next (inner_of_crossed hc)) _ hn
    have hnn' := cap_inner_next H (inner_next (hP.inner (inner_of_crossed hc))) _ hn'
    have hsecond (n : ℕ+) (M : Decorated n) (t : Flag n) (h : ¬ firstFlag M t) :
        tutteNext M (tutteNext M (.inl t)) = .inl (seam M t) := by
      rw [tutteNext_second M t h]
      change Sum.inl (triangleFlag M (triangleOf M t)) = _
      rw [triangleFlag_of_second M t h]
    rw [hsecond _ _ _ ht] at hnn
    rw [hsecond _ _ _ (fun h => ht (hf.mpr h)), ← hP.next a (inner_of_crossed hc),
      ← hP.next _ (inner_next (inner_of_crossed hc))] at hnn'
    exact ⟨diskNext P.filling.2 (diskNext P.filling.2 a), hnn, hnn'⟩

end CriticalFK.P491
