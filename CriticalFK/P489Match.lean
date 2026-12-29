import CriticalFK.P489Cap
import CriticalFK.S48DefsLevel

/-! P489: the flags of an embedded piece, in its own capped sphere and in the capped sphere of the parent. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P489
open ST1 S03 S48 I01 P70

variable {D Q : S08.Filling} {J : JoinedDisk D.1 D.2} {K : JoinedDisk Q.1 Q.2} {u : DiskDart Q.2 → DiskDart D.2}

/-- The same crossed dart. -/
def Same (J : JoinedDisk D.1 D.2) (K : JoinedDisk Q.1 Q.2) (u : DiskDart Q.2 → DiskDart D.2)
    (t : ST1.Flag (ST4.size K.index)) (t' : ST1.Flag (ST4.size J.index)) : Prop :=
  ∃ a, K.darts (.inl t) = .inl (.inl a) ∧ J.darts (.inl t') = .inl (.inl (u a))

variable {t : ST1.Flag (ST4.size K.index)} {t' : ST1.Flag (ST4.size J.index)}

theorem dart_crossed (hJ : J.Exact) {a : DiskDart D.2} (h : J.darts (.inl t') = .inl (.inl a)) : diskCrossed D.2 a := by
  have := (hJ.2.2.2.1 (.inl t')).1 ⟨_, rfl⟩
  rw [h] at this; exact this

theorem Same.link (hJ : J.Exact) (hK : K.Exact) (hu : Emb Q D u) (h : Same J K u t t') :
    Same J K u (across (representative K.sample.1).1.val 1 t) (across (representative J.sample.1).1.val 1 t') := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨diskFlip Q.2 a, ?_, ?_⟩
  · have := hK.2.1 (.inl t)
    rw [h1] at this; exact this
  · have := hJ.2.1 (.inl t')
    rw [h2] at this; exact this.trans (by rw [← hu.flip]; rfl)

/-- The triangle of a matched flag: its uncrossed side is inside of the piece. -/
theorem Same.tri (hJ : J.Exact) (hK : K.Exact) (hu : Emb Q D u) (h : Same J K u t t') :
    Same J K u (seam (representative K.sample.1) t) (seam (representative J.sample.1) t') ∧
    (firstFlag (representative K.sample.1) t ↔ firstFlag (representative J.sample.1) t') ∧
    ∃ b, ¬ Rim Q.2 b ∧ K.darts (.inr (triangleOf _ t)) = .inl (.inl b) ∧
      J.darts (.inr (triangleOf _ t')) = .inl (.inl (u b)) := by
  obtain ⟨a, h1, h2⟩ := h
  set N := representative K.sample.1
  set M := representative J.sample.1
  have ha : ¬ Rim Q.2 a := fun h => rim_uncrossed h (dart_crossed hK h1)
  have ha' : ¬ Rim Q.2 (diskNext Q.2 a) := fun h => ha (rim_next.1 h)
  have r : ∀ b, ¬ Rim Q.2 b → ¬ Rim D.2 (u b) := fun b hb h' => by
    have h4 : ¬ diskCrossed Q.2 b := fun h3 => rim_uncrossed h' ((hu.cross b).2 h3)
    have h5 : ¬ diskCrossed Q.2 (diskNext Q.2 b) := fun h3 =>
      rim_uncrossed (rim_next.2 h') (by rw [hu.next b hb]; exact (hu.cross _).2 h3)
    rcases (inner_tri hb).2 with h6 | h6 | h6
    exacts [h4 h6.1, h4 h6.1, h5 h6.2.1]
  have n1 : K.darts (tutteNext N (.inl t)) = .inl (.inl (diskNext Q.2 a)) := by
    rw [hK.2.2.1, h1, next_inner ha]
  have n2 : J.darts (tutteNext M (.inl t')) = .inl (.inl (u (diskNext Q.2 a))) := by
    rw [hJ.2.2.1, h2, next_inner (r a ha), hu.next a ha]
  have n3 : K.darts (tutteNext N (tutteNext N (.inl t))) = .inl (.inl (diskNext Q.2 (diskNext Q.2 a))) := by
    rw [hK.2.2.1, n1, next_inner ha']
  have n4 : J.darts (tutteNext M (tutteNext M (.inl t'))) = .inl (.inl (u (diskNext Q.2 (diskNext Q.2 a)))) := by
    rw [hJ.2.2.1, n2, next_inner (r _ ha'), hu.next _ ha']
  have c1 := hK.2.2.2.1 (tutteNext N (.inl t))
  have c2 := hJ.2.2.2.1 (tutteNext M (.inl t'))
  rw [n1] at c1
  rw [n2] at c2
  have c3 : (∃ s, tutteNext N (.inl t) = .inl s) ↔ ∃ s, tutteNext M (.inl t') = .inl s :=
    c1.trans ((hu.cross _).symm.trans c2.symm)
  have f1 : ∀ {n : ℕ+} (M : Decorated n) (t : ST1.Flag n), firstFlag M t ↔ ∃ s, tutteNext M (.inl t) = .inl s := by
    intro n M t
    by_cases h : firstFlag M t
    · exact iff_of_true h ⟨_, tutteNext_first M t h⟩
    · refine iff_of_false h ?_
      rintro ⟨s, hs⟩
      rw [tutteNext_second M t h] at hs; cases hs
  have ff : firstFlag N t ↔ firstFlag M t' := (f1 N t).trans (c3.trans (f1 M t').symm)
  have s2 : ∀ {n : ℕ+} (M : Decorated n) (t : ST1.Flag n), firstFlag M t →
      tutteNext M (tutteNext M (.inl t)) = .inr (triangleOf M t) := by
    intro n M t h
    rw [tutteNext_first M t h, tutteNext_second M _ (by rw [firstFlag_seam]; exact not_not.2 h), triangleOf_seam]
  have s3 : ∀ {n : ℕ+} (M : Decorated n) (t : ST1.Flag n), ¬ firstFlag M t →
      tutteNext M (tutteNext M (.inl t)) = .inl (seam M t) := by
    intro n M t h
    rw [tutteNext_second M t h]
    change Sum.inl (triangleFlag M (triangleOf M t)) = _
    rw [triangleFlag_of_second M t h]
  refine ⟨?_, ff, ?_⟩
  · by_cases hf : firstFlag N t
    · exact ⟨_, by rw [← tutteNext_first N t hf]; exact n1, by rw [← tutteNext_first M t' (ff.1 hf)]; exact n2⟩
    · exact ⟨_, by rw [← s3 N t hf]; exact n3, by rw [← s3 M t' (fun h => hf (ff.2 h))]; exact n4⟩
  · by_cases hf : firstFlag N t
    · exact ⟨_, fun h => ha' (rim_next.1 h), by rw [← s2 N t hf]; exact n3, by rw [← s2 M t' (ff.1 hf)]; exact n4⟩
    · exact ⟨_, ha', by rw [← tutteNext_second N t hf]; exact n1,
        by rw [← tutteNext_second M t' (fun h => hf (ff.2 h))]; exact n2⟩

theorem tri_flip (hJ : J.Exact) {b : DiskDart D.2} (h : J.darts (.inr (triangleOf _ t')) = .inl (.inl b)) :
    J.darts (.inr (triangleOf _ (base (representative J.sample.1) t'))) = .inl (.inl (diskFlip D.2 b)) := by
  rw [← flip_tri, hJ.2.1, h]; rfl

/-- If the flag beyond the base is matched, then with the same piece and with the flag beyond the base there. -/
theorem Same.base {Q' : S08.Filling} {K' : JoinedDisk Q'.1 Q'.2} {u' : DiskDart Q'.2 → DiskDart D.2}
    (hJ : J.Exact) (hK : K.Exact) (hK' : K'.Exact) (hu : Emb Q D u) (hu' : Emb Q' D u') (h : Same J K u t t')
    {t₂ : ST1.Flag (ST4.size K'.index)} (h2 : Same J K' u' t₂ (base (representative J.sample.1) t')) :
    ∃ b b', u' b' = u b ∧ K.darts (.inr (triangleOf _ (P489.base (representative K.sample.1) t))) = .inl (.inl b) ∧
      K'.darts (.inr (triangleOf _ t₂)) = .inl (.inl b') ∧
      (firstFlag (representative K'.sample.1) t₂ ↔ ¬ firstFlag (representative K.sample.1) t) := by
  obtain ⟨-, h4, b, -, h5, h6⟩ := h.tri hJ hK hu
  obtain ⟨-, h7, b', -, h8, h9⟩ := h2.tri hJ hK' hu'
  refine ⟨diskFlip Q.2 b, b', ?_, tri_flip hK h5, h8, ?_⟩
  · have := tri_flip hJ h6
    rw [h9] at this
    rw [← hu.flip]; exact Sum.inl.inj (Sum.inl.inj this)
  · rw [h7, first_base, h4]

theorem Same.base_eq (hJ : J.Exact) (hK : K.Exact) (hu : Emb Q D u) (h : Same J K u t t')
    {t₂ : ST1.Flag (ST4.size K.index)} (h2 : Same J K u t₂ (P489.base (representative J.sample.1) t')) :
    t₂ = P489.base (representative K.sample.1) t := by
  obtain ⟨b, b', e, h3, h4, h5⟩ := h.base hJ hK hK hu hu h2
  obtain rfl := hu.inj e
  have h6 := Sum.inr.inj (K.darts.injective (h4.trans h3.symm))
  rcases (triangleOf_eq_iff _ _ _).1 h6 with h7 | h7
  · exact h7.symm
  · exfalso
    have h8 : firstFlag (representative K.sample.1) (P489.base (representative K.sample.1) t) ↔
        ¬ firstFlag (representative K.sample.1) t₂ := by rw [h7, firstFlag_seam]
    rw [first_base, h5, not_not] at h8
    tauto

/-- If the flag beyond the base is not matched with the piece, then it belongs to the ring of the piece. -/
theorem Same.base_ring (hJ : J.Exact) (hK : K.Exact) (hu : Emb Q D u) (h : Same J K u t t')
    (hn : ∀ t₂, ¬ Same J K u t₂ (P489.base (representative J.sample.1) t')) :
    ∃ i b, RFlag K i b (P489.base (representative K.sample.1) t) := by
  set N := representative K.sample.1
  set M := representative J.sample.1
  rcases hc : K.darts (.inl (P489.base N t)) with (a | a) | ⟨i, b⟩
  · exfalso
    obtain ⟨-, h4, b, -, h5, h6⟩ := h.tri hJ hK hu
    have h7 := tri_flip hK h5
    have h8 := tri_flip hJ h6
    rw [hu.flip] at h8
    set b' := diskFlip Q.2 b
    -- the triangle beyond the base lies in the piece, there and here
    have ha : ¬ Rim Q.2 a := fun h => rim_uncrossed h (dart_crossed hK hc)
    have hb' : ¬ Rim Q.2 b' := by
      have n1 : K.darts (tutteNext N (.inl (P489.base N t))) = .inl (.inl (diskNext Q.2 a)) := by
        rw [hK.2.2.1, hc, next_inner ha]
      have ha' : ¬ Rim Q.2 (diskNext Q.2 a) := fun h => ha (rim_next.1 h)
      by_cases hf : firstFlag N (P489.base N t)
      · have n2 : K.darts (tutteNext N (tutteNext N (.inl (P489.base N t)))) = .inl (.inl (diskNext Q.2 (diskNext Q.2 a))) := by
          rw [hK.2.2.1, n1, next_inner ha']
        rw [tutteNext_first N _ hf, tutteNext_second N _ (by rw [firstFlag_seam]; exact not_not.2 hf), triangleOf_seam, h7] at n2
        rw [Sum.inl.inj (Sum.inl.inj n2)]; exact fun h => ha' (rim_next.1 h)
      · rw [tutteNext_second N _ hf, h7] at n1
        rw [Sum.inl.inj (Sum.inl.inj n1)]; exact ha'
    have r : ¬ Rim D.2 (u b') := fun h' => by
      have h4 : ¬ diskCrossed Q.2 b' := fun h3 => rim_uncrossed h' ((hu.cross b').2 h3)
      have h5 : ¬ diskCrossed Q.2 (diskNext Q.2 b') := fun h3 =>
        rim_uncrossed (rim_next.2 h') (by rw [hu.next b' hb']; exact (hu.cross _).2 h3)
      rcases (inner_tri hb').2 with h6 | h6 | h6
      exacts [h4 h6.1, h4 h6.1, h5 h6.2.1]
    have m1 : Same J K u (triangleFlag N (triangleOf N (P489.base N t))) (triangleFlag M (triangleOf M (P489.base M t'))) := by
      refine ⟨diskNext Q.2 b', ?_, ?_⟩
      · have := hK.2.2.1 (.inr (triangleOf N (P489.base N t)))
        rw [h7, next_inner hb'] at this; exact this
      · have := hJ.2.2.1 (.inr (triangleOf M (P489.base M t')))
        rw [h8, next_inner r, hu.next b' hb'] at this; exact this
    by_cases hf : firstFlag M (P489.base M t')
    · rw [triangleFlag_of_first M _ hf] at m1
      exact hn _ m1
    · have m2 := (m1.tri hJ hK hu).1
      rw [triangleFlag_of_second M _ hf, seam_involutive] at m2
      exact hn _ m2
  · exact Fin.elim0 a
  · exact ⟨i, b, hc⟩

theorem Same.unique (hu : Emb Q D u) (h : Same J K u t t') {t₂ : ST1.Flag (ST4.size K.index)} (h2 : Same J K u t₂ t') :
    t₂ = t := by
  obtain ⟨a, h1, h3⟩ := h
  obtain ⟨b, h4, h5⟩ := h2
  rw [h3] at h5
  obtain rfl := hu.inj (Sum.inl.inj (Sum.inl.inj h5))
  exact Sum.inl.inj (K.darts.injective (h4.trans h1.symm))

theorem unmatched_dart (hJ : J.Exact) (t' : ST1.Flag (ST4.size J.index)) :
    (∃ a, J.darts (.inl t') = .inl (.inl a) ∧ diskCrossed D.2 a) ∨ ∃ i b, RFlag J i b t' := by
  rcases hc : J.darts (.inl t') with (a | a) | ⟨i, b⟩
  · exact .inl ⟨a, rfl, dart_crossed hJ hc⟩
  · exact Fin.elim0 a
  · exact .inr ⟨i, b, hc⟩

end CriticalFK.P489
