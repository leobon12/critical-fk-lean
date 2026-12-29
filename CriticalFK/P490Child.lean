import CriticalFK.P490Near

/-! P490: a piece of a disk, seen in the capped sphere of the piece and in that of the disk: neighbouring flags
correspond, and the corners `v`, `f` are exchanged when the colours are. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84

variable {D : S08.Filling} {J : JoinedDisk D.1 D.2} {P : Piece D} {J' : JoinedDisk P.filling.1 P.filling.2}

theorem nonring_dart (h : J.Exact) {t : Flag (ST4.size J.index)} (ht : ¬ Ring J t) :
    ∃ a, J.darts (.inl t) = .inl (.inl a) ∧ diskCrossed D.2 a := (flag_cases t h).resolve_left ht

/-- The base of the triangle of a first flag, and the base of the triangle on its other side. -/
theorem base_dart (h : J.Exact) {t : Flag (ST4.size J.index)} (hf : P70.firstFlag (mp J) t) {a : DiskDart D.2}
    (ht : J.darts (.inl t) = .inl (.inl a)) : ∃ d, J.darts (.inr (triangleOf (mp J) t)) = .inl (.inl d) ∧
      ¬ Slot D.2 d ∧ a = diskNext D.2 d ∧
      J.darts (.inr (triangleOf (mp J) (P70.otherSeam (mp J) t))) = .inl (.inl (diskFlip D.2 d)) := by
  have h1 : ¬ ringCrossed D.2 pointDisk (J.darts (.inr (triangleOf (mp J) t))) := fun h2 => by
    obtain ⟨u, hu⟩ := (h.2.2.2.1 _).2 h2; cases hu
  have h2 : tutteNext (mp J) (.inr (triangleOf (mp J) t)) = .inl t := congrArg Sum.inl (P70.triangleFlag_of_first _ t hf)
  rcases h3 : J.darts (.inr (triangleOf (mp J) t)) with (d | d) | y
  · refine ⟨d, rfl, ?_⟩
    have h4 := darts_next h h3
    rw [h2, ht] at h4
    rcases h4 with ⟨i, -, h4⟩ | ⟨h4, h5⟩
    · cases h4
    · refine ⟨h4, Sum.inl.inj (Sum.inl.inj h5), ?_⟩
      rw [← P70.tutteFlip_triangleOf, h.2.1, h3]; rfl
  · exact Fin.elim0 d
  · rw [h3] at h1; exact (h1 trivial).elim

variable (hJ : J.Exact) (hJ' : J'.Exact) (hP : Sub D P)
include hJ hJ' hP

theorem exists_same {t : Flag (ST4.size J'.index)} (ht : ¬ Ring J' t) : ∃ t', SameFlag J P J' t t' := by
  obtain ⟨a, h1, h2⟩ := nonring_dart hJ' ht
  obtain ⟨t', h3⟩ := darts_inl ((hP.cross a).1 h2) hJ
  exact ⟨t', a, h1, h3⟩

theorem same_one {t : Flag (ST4.size J'.index)} {t' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t') :
    SameFlag J P J' (across (mp J').1.val 1 t) (across (mp J).1.val 1 t') := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨diskFlip _ a, (hJ'.2.1 (.inl t)).trans (by rw [h1]; rfl), (hJ.2.1 (.inl t')).trans ?_⟩
  rw [h2, hP.flip]; rfl

omit hJ hJ' hP in
theorem same_unique {t : Flag (ST4.size J'.index)} {t' t'' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t')
    (h' : SameFlag J P J' t t'') : t' = t'' := by
  obtain ⟨a, h1, h2⟩ := h
  obtain ⟨b, h3, h4⟩ := h'
  obtain rfl : a = b := Sum.inl.inj (Sum.inl.inj (h1.symm.trans h3))
  exact Sum.inl.inj (J.darts.injective (h2.trans h4.symm))

theorem same_seam_first {t : Flag (ST4.size J'.index)} {t' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t')
    (hf : P70.firstFlag (mp J') t) : P70.firstFlag (mp J) t' ∧ SameFlag J P J' (seam (mp J') t) (seam (mp J) t') := by
  obtain ⟨a, h1, h2⟩ := h
  have h3 := darts_next hJ' h1
  rw [P70.tutteNext_first _ _ hf] at h3
  obtain ⟨h3, h4⟩ := h3.resolve_left (by
    rintro ⟨i, -, h4⟩
    exact not_ring h1 ((ring_seam_iff hJ' t).1 ⟨_, h4⟩))
  obtain ⟨h5, h6⟩ := hP.next a h3
  have h7 := ((darts_next hJ h2).resolve_left fun ⟨i, h8, _⟩ => h6 ⟨_, h8⟩).2
  have h8 : diskCrossed D.2 (diskNext D.2 (P.dart a)) := by
    rw [← h5]
    refine (hP.cross _).1 ?_
    have := (hJ'.2.2.2.1 (.inl (seam (mp J') t))).1 ⟨_, rfl⟩
    rwa [h4] at this
  obtain ⟨u, hu⟩ := (hJ.2.2.2.1 (tutteNext (mp J) (.inl t'))).2 (by rw [h7]; exact h8)
  have hf' : P70.firstFlag (mp J) t' := by
    by_contra h9
    rw [P70.tutteNext_second _ _ h9] at hu; cases hu
  refine ⟨hf', _, h4, ?_⟩
  rw [← P70.tutteNext_first _ _ hf', h7, h5]

theorem same_seam {t : Flag (ST4.size J'.index)} {t' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t') :
    (P70.firstFlag (mp J') t ↔ P70.firstFlag (mp J) t') ∧ SameFlag J P J' (seam (mp J') t) (seam (mp J) t') := by
  by_cases hf : P70.firstFlag (mp J') t
  · obtain ⟨h1, h2⟩ := same_seam_first hJ hJ' hP h hf
    exact ⟨iff_of_true hf h1, h2⟩
  · have hn : ¬ Ring J' (seam (mp J') t) := fun h1 => by
      obtain ⟨a, h2, -⟩ := h
      exact not_ring h2 ((ring_seam_iff hJ' t).1 h1)
    obtain ⟨u', hu⟩ := exists_same hJ hJ' hP hn
    obtain ⟨h1, h2⟩ := same_seam_first hJ hJ' hP hu ((P70.firstFlag_seam _ t).2 hf)
    rw [P70.seam_involutive] at h2
    obtain rfl := same_unique h h2
    rw [P70.seam_involutive]
    exact ⟨iff_of_false hf ((P70.firstFlag_seam _ _).not.2 (not_not.2 h1)), hu⟩

/-- Across the other side of a first flag. -/
theorem other_first {t : Flag (ST4.size J'.index)} {t' : Flag (ST4.size J.index)} {a : DiskDart P.filling.2}
    (h1 : J'.darts (.inl t) = .inl (.inl a)) (h2 : J.darts (.inl t') = .inl (.inl (P.dart a)))
    (hf : P70.firstFlag (mp J') t) : ∃ d, ¬ Slot P.filling.2 d ∧ a = diskNext _ d ∧
      ((Ring J' (P70.otherSeam (mp J') t) ∧ Slot P.filling.2 (diskFlip _ d)) ∨
        SameFlag J P J' (P70.otherSeam (mp J') t) (P70.otherSeam (mp J) t')) := by
  have hf' := (same_seam_first hJ hJ' hP ⟨a, h1, h2⟩ hf).1
  obtain ⟨d, -, h4, rfl, h5⟩ := base_dart hJ' hf h1
  obtain ⟨d', -, -, h8, h9⟩ := base_dart hJ hf' h2
  obtain rfl : P.dart d = d' := next_inj D.2 ((hP.next d h4).1.symm.trans h8)
  refine ⟨d, h4, rfl, ?_⟩
  have hs : ∀ {n : ℕ+} (M : Decorated n) (t : Flag n), P70.firstFlag M t →
      tutteNext M (.inr (triangleOf M (P70.otherSeam M t))) = .inl (seam M (P70.otherSeam M t)) := fun M t h =>
    congrArg Sum.inl (P70.triangleFlag_of_second M _ ((P70.firstFlag_otherSeam M t).not.2 (not_not.2 h)))
  have h6 := darts_next hJ' h5
  rw [hs _ _ hf] at h6
  rcases h6 with ⟨i, h6, h7⟩ | ⟨h6, h7⟩
  · exact .inl ⟨(ring_seam_iff hJ' _).1 ⟨_, h7⟩, _, h6⟩
  · right
    obtain ⟨h10, h11⟩ := hP.next _ h6
    rw [← hP.flip] at h9
    have h12 := ((darts_next hJ h9).resolve_left fun ⟨i, h8, _⟩ => h11 ⟨_, h8⟩).2
    rw [hs _ _ hf', ← h10] at h12
    have := (same_seam hJ hJ' hP ⟨_, h7, h12⟩).2
    rwa [P70.seam_involutive, P70.seam_involutive] at this

theorem same_other {t : Flag (ST4.size J'.index)} {t' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t')
    (hn : ¬ Ring J' (P70.otherSeam (mp J') t)) : SameFlag J P J' (P70.otherSeam (mp J') t) (P70.otherSeam (mp J) t') := by
  by_cases hf : P70.firstFlag (mp J') t
  · obtain ⟨a, h1, h2⟩ := h
    obtain ⟨d, -, -, h3⟩ := other_first hJ hJ' hP h1 h2 hf
    exact h3.resolve_left fun h4 => hn h4.1
  · have hc : ∀ {n : ℕ+} (M : Decorated n) (t : Flag n), P70.otherSeam M (seam M t) = seam M (P70.otherSeam M t) :=
      fun M t => by rw [P70.otherSeam_seam, P70.seam_otherSeam]
    obtain ⟨a, h1, h2⟩ := (same_seam hJ hJ' hP h).2
    obtain ⟨d, -, -, h3⟩ := other_first hJ hJ' hP h1 h2 ((P70.firstFlag_seam _ t).2 hf)
    rw [hc, hc] at h3
    have h4 := h3.resolve_left fun h4 => hn ((ring_seam_iff hJ' _).1 h4.1)
    have := (same_seam hJ hJ' hP h4).2
    rwa [P70.seam_involutive, P70.seam_involutive] at this

omit hJ hJ' hP

theorem swap_corner (b : Bool) : swapCorners (triangleCorner (cr b)) = triangleCorner (cr (!b)) := by
  cases b
  · exact swapCorners_corner_zero
  · exact swapCorners_corner_two

theorem same_corner {m n : ℕ+} (t : Flag m) (t' : Flag n) (b : Bool) :
    samePoint t t' (triangleCorner (cr (if b then t.2 else !t.2))) = triangleCorner (cr (if b then t'.2 else !t'.2)) := by
  unfold samePoint
  split_ifs with h1 h2 h2
  · rw [h1]
  · rw [h1]
  · rw [swap_corner]; congr 2; cases h3 : t.2 <;> cases h4 : t'.2 <;> simp_all
  · rw [swap_corner]; congr 2; cases h3 : t.2 <;> cases h4 : t'.2 <;> simp_all

include hJ hJ' hP

/-- **The way out of a piece**: next to a ring flag the corner `v` is an end of a boundary dart of the piece. -/
theorem exit_slot {t : Flag (ST4.size J'.index)} {t' : Flag (ST4.size J.index)} (h : SameFlag J P J' t t')
    (ho : Occ (mp J') t) (hr : Ring J' (P70.otherSeam (mp J') t)) : ∃ b, Slot P.filling.2 b ∧
      (spot J t' (samePoint t t' (triangleCorner 0)) = origin J (P.dart b) ∨
        spot J t' (samePoint t t' (triangleCorner 0)) = origin J (diskFlip D.2 (P.dart b))) := by
  have hturn := (origin_Turn hJ).next
  have hfi := first_iff (mp J') t
  by_cases hf : P70.firstFlag (mp J') t
  · obtain ⟨a, h1, h2⟩ := h
    have hb : t.2 = false := (hfi.1 hf).2 ho
    obtain ⟨d, h3, rfl, h4⟩ := other_first hJ hJ' hP h1 h2 hf
    have h5 : Slot P.filling.2 (diskFlip _ d) := (h4.resolve_right fun h5 => by
      obtain ⟨a, h6, -⟩ := h5; exact not_ring h6 hr).2
    refine ⟨_, h5, .inl ?_⟩
    have h6 := same_corner t t' true
    simp only [ite_true, hb] at h6
    rw [show triangleCorner 0 = triangleCorner (cr false) from rfl, h6, hP.flip, ← hturn, ← (hP.next d h3).1, origin_eq h2]
    rfl
  · have hb : t.2 = true := by
      cases hb : t.2
      · exact (hf (hfi.2 (iff_of_true hb ho))).elim
      · rfl
    have hs := (same_seam hJ hJ' hP h).2
    obtain ⟨b0, h1, h2⟩ := hs
    have hf1 := (P70.firstFlag_seam _ t).2 hf
    obtain ⟨d, h3, rfl, h4⟩ := other_first hJ hJ' hP h1 h2 hf1
    have h5 : Slot P.filling.2 (diskFlip _ d) := (h4.resolve_right fun h5 => by
      obtain ⟨a, h6, -⟩ := h5
      refine not_ring h6 ?_
      rw [P70.otherSeam_seam, ← P70.seam_otherSeam]; exact (ring_seam_iff hJ' _).2 hr).2
    obtain ⟨a, h6, h7⟩ := h
    have h8 : a = diskNext _ (diskNext _ d) := by
      have h9 := darts_next hJ' h1
      rw [P70.tutteNext_first _ _ hf1, P70.seam_involutive, h6] at h9
      rcases h9 with ⟨i, -, h9⟩ | ⟨-, h9⟩
      · cases h9
      · exact Sum.inl.inj (Sum.inl.inj h9)
    have h9 : ¬ Slot P.filling.2 a := fun h10 => h10.uncrossed (by
      have := (hJ'.2.2.2.1 (.inl t)).1 ⟨_, rfl⟩
      rwa [h6] at this)
    refine ⟨_, h5, .inr ?_⟩
    have h10 := same_corner t t' false
    simp only [Bool.false_eq_true, ite_false, hb, Bool.not_true] at h10
    rw [show triangleCorner 0 = triangleCorner (cr false) from rfl, h10, hP.flip, flip_flip]
    have h11 : J.darts (tutteFlip (mp J) (.inl t')) = .inl (.inl (diskFlip D.2 (P.dart a))) := by rw [hJ.2.1, h7]; rfl
    have h12 := origin_eq h11
    rw [flip_origin] at h12
    refine h12.symm.trans ?_
    rw [← hturn, ← (hP.next a h9).1, h8, (triangle h3).1]

end CriticalFK.P490
