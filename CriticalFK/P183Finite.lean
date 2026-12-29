import CriticalFK.P183Labels

/-! C5.13. A physical class meets only finitely many (side, height) pairs. Of
`Polarity` only the first clause (no two real times on one side class) is used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P183
open CriticalFK.S07 CriticalFK.S09

variable {v : CornerPath}

theorem link_refl (u : Occurrence v) : DirectLink v u u := by
  refine ⟨rfl, rfl, fun r hr => ?_⟩
  have : r = u.val.2 := le_antisymm (by simpa using hr.2) (by simpa using hr.1)
  rw [this]; rfl

theorem link_symm {u w : Occurrence v} (h : DirectLink v u w) : DirectLink v w u := by
  refine ⟨h.1.symm, h.2.1.symm, fun r hr => ?_⟩
  rw [← h.2.1, ← h.1]
  exact h.2.2 r (by rwa [min_comm, max_comm])

theorem link_trans {u w x : Occurrence v} (h1 : DirectLink v u w) (h2 : DirectLink v w x) :
    DirectLink v u x := by
  refine ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun r hr => ?_⟩
  have k2 : ∀ r ∈ Icc (min w.val.2 x.val.2) (max w.val.2 x.val.2),
      occurrenceHeight u ≤ contourHeight v u.val.1 r := fun r hr => by
    rw [h1.2.1, h1.1]; exact h2.2.2 r hr
  rcases le_total r w.val.2 with h | h
  · rcases min_le_iff.1 hr.1 with h' | h'
    · exact h1.2.2 r ⟨min_le_of_left_le h', le_max_of_le_right h⟩
    · exact k2 r ⟨min_le_of_right_le h', le_max_of_le_left h⟩
  · rcases le_max_iff.1 hr.2 with h' | h'
    · exact h1.2.2 r ⟨min_le_of_right_le h, le_max_of_le_left h'⟩
    · exact k2 r ⟨min_le_of_left_le h, le_max_of_le_right h'⟩

theorem target_height (hv : CornerRegular v) {u : Occurrence v} (h : IsTargetCopy v u) :
    occurrenceHeight u = 0 := by
  rcases h with h | h <;> rw [occurrenceHeight, h]
  · exact height_zero _ _
  · exact height_end hv _

/-- Tip copies have positive height: the target class contains no real time. -/
theorem tip_height_pos (hv : CornerRegular v)
    (hc : ∀ a, ContinuousOn (contourHeight v a) (Icc 0 (contourEnd v a)))
    {t : ℝ≥0} {u : Occurrence v} (h : IsTipCopy v t u) : 0 < occurrenceHeight u := by
  have ha := (height_after hv u.val.1 h.1).symm ▸ sidePath_pos hv u.val.1 h.1
  rcases h.2 with h2 | h2 <;> rw [occurrenceHeight, h2]
  · rcases eq_or_ne t 0 with rfl | h0
    · rwa [(no_duration_zero v _).1, ← (no_duration_zero v u.val.1).2]
    · rw [height_before hv _ (hc _) (pos_iff_ne_zero.2 h0) h.1]
      exact hv.2.2.2.2.1 _ t (pos_iff_ne_zero.2 h0) h.1
  · exact ha

/-- Invariant of contact: height zero, linkage to a tip copy at one fixed time,
or a single direct class containing neither kind of copy. -/
theorem contact_invariant (hv : CornerRegular v)
    (hc : ∀ a, ContinuousOn (contourHeight v a) (Icc 0 (contourEnd v a)))
    (hp : ∀ a s t, RecordLink v a s t → s = t) {u w : Occurrence v} (h : Contact v u w) :
    (occurrenceHeight u = 0 ↔ occurrenceHeight w = 0) ∧
    (∀ t, (∃ p, IsTipCopy v t p ∧ DirectLink v p u) ↔ ∃ p, IsTipCopy v t p ∧ DirectLink v p w) ∧
    (DirectLink v u w ∨ (occurrenceHeight u = 0 ∧ occurrenceHeight w = 0) ∨
      ∃ t, (∃ p, IsTipCopy v t p ∧ DirectLink v p u) ∧ ∃ p, IsTipCopy v t p ∧ DirectLink v p w) := by
  induction h with
  | refl u => exact ⟨Iff.rfl, fun _ => Iff.rfl, Or.inl (link_refl u)⟩
  | symm u w _ ih =>
    refine ⟨ih.1.symm, fun t => (ih.2.1 t).symm, ?_⟩
    rcases ih.2.2 with h | h | ⟨t, h⟩
    · exact Or.inl (link_symm h)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨t, h.symm⟩)
  | trans u w x _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun t => (ih1.2.1 t).trans (ih2.2.1 t), ?_⟩
    rcases ih1.2.2 with h | h | ⟨t, h⟩
    · rcases ih2.2.2 with h' | h' | ⟨t, h'⟩
      · exact Or.inl (link_trans h h')
      · exact Or.inr (Or.inl ⟨ih1.1.2 h'.1, h'.2⟩)
      · exact Or.inr (Or.inr ⟨t, (ih1.2.1 t).2 h'.1, h'.2⟩)
    · exact Or.inr (Or.inl ⟨h.1, ih2.1.1 h.2⟩)
    · exact Or.inr (Or.inr ⟨t, h.1, (ih2.2.1 t).1 h.2⟩)
  | rel u w h =>
    rcases h with h | ⟨t, h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by rw [h.2.1], fun t => ⟨?_, ?_⟩, Or.inl h⟩
      · rintro ⟨p, h1, h2⟩; exact ⟨p, h1, link_trans h2 h⟩
      · rintro ⟨p, h1, h2⟩; exact ⟨p, h1, link_trans h2 (link_symm h)⟩
    · have e : ∀ {x : Occurrence v} {s}, IsTipCopy v t x →
          (∃ p, IsTipCopy v s p ∧ DirectLink v p x) → s = t := by
        rintro x s hx ⟨p, hp1, hp2⟩
        exact hp p.val.1 s t ⟨p, x, rfl, hp2.1.symm, hp1, hx, hp2⟩
      refine ⟨iff_of_false (tip_height_pos hv hc h1).ne' (tip_height_pos hv hc h2).ne',
        fun s => ⟨fun h => ?_, fun h => ?_⟩,
        Or.inr (Or.inr ⟨t, ⟨u, h1, link_refl u⟩, w, h2, link_refl w⟩)⟩
      · rw [e h1 h]; exact ⟨w, h2, link_refl w⟩
      · rw [e h2 h]; exact ⟨u, h1, link_refl u⟩
    · have e1 := target_height hv h1
      have e2 := target_height hv h2
      have no : ∀ {x : Occurrence v} {s}, occurrenceHeight x = 0 →
          ¬ ∃ p, IsTipCopy v s p ∧ DirectLink v p x := by
        rintro x s hx ⟨p, hp1, hp2⟩
        exact (tip_height_pos hv hc hp1).ne' (hp2.2.1.trans hx)
      exact ⟨iff_of_true e1 e2, fun s => iff_of_false (no e1) (no e2), Or.inr (Or.inl ⟨e1, e2⟩)⟩

/-- A contact class meets finitely many (side, height) pairs. -/
theorem finite_labels (hv : CornerRegular v)
    (hc : ∀ a, ContinuousOn (contourHeight v a) (Icc 0 (contourEnd v a)))
    (hp : ∀ a s t, RecordLink v a s t → s = t) (u : Occurrence v) :
    {q : Side × ℝ | ∃ w, Contact v u w ∧ q = (w.val.1, occurrenceHeight w)}.Finite := by
  have hS : (univ : Set Side).Finite := by
    refine (Set.toFinite ({Side.left, Side.right} : Set Side)).subset fun a _ => ?_
    cases a <;> simp
  by_cases ht : ∃ t p, IsTipCopy v t p ∧ DirectLink v p u
  · obtain ⟨t, p, hp1, hp2⟩ := ht
    have hF := (hS.image fun a => (a, contourHeight v a (contourBefore v a t))).union
      (hS.image fun a => (a, contourHeight v a (contourAfter v a t)))
    refine hF.subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := ((contact_invariant hv hc hp hw).2.1 t).1 ⟨p, hp1, hp2⟩
    rw [← hx2.1, ← hx2.2.1]
    rcases hx1.2 with h | h
    · exact Or.inl ⟨x.val.1, mem_univ _, by rw [occurrenceHeight, h]⟩
    · exact Or.inr ⟨x.val.1, mem_univ _, by rw [occurrenceHeight, h]⟩
  · refine ((hS.image fun a => (a, (0 : ℝ))).union
      (finite_singleton (u.val.1, occurrenceHeight u))).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases (contact_invariant hv hc hp hw).2.2 with h | h | ⟨t, ⟨p, h⟩, -⟩
    · exact Or.inr (by rw [mem_singleton_iff, h.1, h.2.1])
    · exact Or.inl ⟨w.val.1, mem_univ _, by rw [h.2]⟩
    · exact absurd ⟨t, p, h⟩ ht

/-- C5.13; the only hypotheses are those inside the statement. -/
theorem C5_13_of : S09.C5_13 := by
  intro D b hb hpol t post z ht h0
  have key : ∀ q ∈ branchFrontierFiber b t post z, ∃ w : Occurrence (branchPath b),
      occurrenceImage b w = z ∧ q = (w.val.1, occurrenceHeight w) := by
    rintro ⟨a, h⟩ ⟨hh0, hh, hz⟩
    have hm := coordinate_mem hb a post ht
    have hne := choices_nonempty hb a (zero_le_one.trans hm.1) hm.2.le hh0
      (hh.trans_eq (height_state hb a post ht h0).symm)
    have hr := sSup_mem_choices hb a hne
    have hr' := And.intro hr.1 (hr.2.1.trans hr.2.2.1)
    refine ⟨⟨(a, _), hr'⟩, ?_, Prod.ext rfl hr.2.2.2.1.symm⟩
    rw [← hz, Bstate, S09.B, branchPoint, dite_eq_left hr']
  rcases (branchFrontierFiber b t post z).eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [he]; exact finite_empty
  obtain ⟨u, hu, -⟩ := key q hq
  refine (finite_labels hb.1 (fun a => (hb.2.2.2 a).1) hpol.1 u).subset fun p hp => ?_
  obtain ⟨w, hw, hpw⟩ := key p hp
  exact ⟨w, (hb.2.1 u w).1 (hu.trans hw.symm), hpw⟩

end CriticalFK.P183
