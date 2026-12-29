import CriticalFK.P1335Swap
import CriticalFK.P1587Connected
import CriticalFK.P660MixedLaw

/-! P1781: a cut at a flag and a crossed dart of one of its disks name exactly one marked flag. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1781
open I01 S03 ST1

variable {n : ℕ+}

/-- The loop of a flag. -/
abbrev lp (M : ST1.F n) (t : Flag n) : Interface (representative M).1.val (representative M).2 :=
  (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t

/-- The sphere is cut at `s` with code `q`, and the flag `t` is the dart `z`. -/
def Hit (M : ST1.F n) (s t : Flag n) (q : P191.CutCode) (z : RingDart q.2.2.1 q.2.2.2) : Prop :=
  ∃ e, RingInOriginal ⟨M, lp M s, s, rfl⟩ q.2.1 q.2.2.1 q.2.2.2 e ∧ e (.inl t) = z

theorem to_iso {M : ST1.F n} {s : Flag n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {e}
    (h : RingInOriginal ⟨M, lp M s, s, rfl⟩ w D E e) :
    P84.Iso (tutteFlip (representative M)) (tutteNext (representative M)) (P84.linkSide (representative M))
      (ringFlip D E) (ringNext w D E) (ringCrossed D E) e := ⟨h.1, h.2.1, h.2.2.1⟩

theorem to_cut {M : ST1.F n} {s : Flag n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {e}
    (h : RingInOriginal ⟨M, lp M s, s, rfl⟩ w D E e) : P84.CutAt M s w D E :=
  ⟨e, to_iso h, h.2.2.2⟩

theorem code_unique {M : ST1.F n} {s : Flag n} {q q' : P191.CutCode} {e e'}
    (h : RingInOriginal ⟨M, lp M s, s, rfl⟩ q.2.1 q.2.2.1 q.2.2.2 e)
    (h' : RingInOriginal ⟨M, lp M s, s, rfl⟩ q'.2.1 q'.2.2.1 q'.2.2.2 e') : q = q' := by
  obtain ⟨⟨k, l⟩, w, D, E⟩ := q
  obtain ⟨⟨k', l'⟩, w', D', E'⟩ := q'
  obtain ⟨h1, h2⟩ := P84.cut_types (to_cut h) (to_cut h')
  dsimp only at h1 h2
  subst h1 h2
  obtain ⟨h1, h2, h3⟩ := P84.cut_unique (to_cut h) (to_cut h')
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]

theorem dart_unique {M : ST1.F n} {s : Flag n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {e e'}
    (h : RingInOriginal ⟨M, lp M s, s, rfl⟩ w D E e) (h' : RingInOriginal ⟨M, lp M s, s, rfl⟩ w D E e') : e = e' := by
  refine P84.Iso.rigid (P84.side_facts P70.U3_tutte_of M).conn (P70.tutteFlipPerm (representative M)).injective
    (P70.tutteNextPerm (representative M)).injective (to_iso h) (to_iso h') (x := .inl s) ?_
  obtain ⟨-, -, -, i, hi, h1⟩ := h
  obtain ⟨-, -, -, j, hj, h2⟩ := h'
  rw [h1, h2, Fin.ext (hi.trans hj.symm)]

/-- The cut at a flag with bit `false` exists; it is the one of `P191.cutDirac`. -/
theorem code_exists (M : ST1.F n) {s : Flag n} (hs : s.2 = false) :
    ∃ q : P191.CutCode, (∃ e, RingInOriginal ⟨M, lp M s, s, rfl⟩ q.2.1 q.2.2.1 q.2.2.2 e) ∧
      P191.cutDirac M (lp M s) s = Measure.dirac q := by
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := ⟨M, lp M s, s, rfl⟩) hs rfl rfl
  refine ⟨⟨(bluePerimeter (representative M) (lp M s), redPerimeter (representative M) (lp M s)), q⟩, P505.ringInOriginal_of_cut (P85.selected_spec hq), ?_⟩
  unfold P191.cutDirac
  rw [dite_eq_left ⟨rfl, hs⟩]
  dsimp only at hq ⊢
  rw [hq]
  rfl

/-- **One marked flag for each cut**, if the named dart is crossed; none otherwise. -/
theorem count_hits {A : Type} (code : A → P191.CutCode) (hc : Function.Injective code)
    (z : ∀ a, DiskDart (code a).2.2.1 ⊕ DiskDart (code a).2.2.2) (cr : Prop)
    (hz : ∀ a, ringCrossed (code a).2.2.1 (code a).2.2.2 (.inl (z a)) ↔ cr) (M : ST1.F n)
    (L : Interface (representative M).1.val (representative M).2) (s : Flag n) :
    (∑ t : Flag n, if L ≠ lp M t ∧ lp M s = L ∧ s.2 = false ∧ ∃ a, Hit M s t (code a) (.inl (z a)) then (1 : ℝ≥0∞) else 0) =
      if cr then P191.cutDirac M L s (range code) else 0 := by
  by_cases H : lp M s = L ∧ s.2 = false
  swap
  · have e1 : P191.cutDirac M L s = 0 := by unfold P191.cutDirac; rw [dite_eq_right H]
    rw [e1, Finset.sum_eq_zero fun t _ => ite_eq_right fun h => H ⟨h.2.1, h.2.2.1⟩]
    simp
  obtain ⟨rfl, hs⟩ := H
  obtain ⟨q, ⟨e, he⟩, hq⟩ := code_exists M hs
  rw [hq, Measure.dirac_apply]
  by_cases hr : q ∈ range code
  · obtain ⟨a, rfl⟩ := hr
    have key : ∀ t, (lp M s ≠ lp M t ∧ lp M s = lp M s ∧ s.2 = false ∧ ∃ a, Hit M s t (code a) (.inl (z a))) ↔ e (.inl t) = .inl (z a) := by
      intro t
      constructor
      · rintro ⟨-, -, -, b, e', h1, h2⟩
        obtain rfl := hc (code_unique h1 he)
        rw [← dart_unique h1 he]; exact h2
      · intro h
        refine ⟨fun h1 => ?_, rfl, hs, a, e, he, h⟩
        obtain ⟨r, hr⟩ := P1587.ring_all he (t := t) h1.symm
        cases h.symm.trans hr
    refine (Finset.sum_congr rfl fun t _ => if_congr (key t) rfl rfl).trans ?_
    rw [indicator_of_mem (mem_range_self a)]
    split_ifs with h
    · obtain ⟨t, ht⟩ := (he.2.2.1 (e.symm (.inl (z a)))).2 (by rw [e.apply_symm_apply]; exact (hz a).2 h)
      have ht' : e (.inl t) = .inl (z a) := by rw [← ht, e.apply_symm_apply]
      rw [Finset.sum_eq_single t]
      · rw [ite_eq_left ht']; rfl
      · intro u _ hu
        exact ite_eq_right fun h1 => hu (Sum.inl.inj (e.injective (h1.trans ht'.symm)))
      · exact fun h1 => absurd (Finset.mem_univ t) h1
    · refine Finset.sum_eq_zero fun t _ => ite_eq_right fun h1 => h ((hz a).1 ?_)
      rw [← h1]; exact (he.2.2.1 _).1 ⟨t, rfl⟩
  · rw [indicator_of_notMem hr, Finset.sum_eq_zero, ite_self]
    intro t _
    refine ite_eq_right ?_
    rintro ⟨-, -, -, b, e', h1, -⟩
    exact hr ⟨b, code_unique h1 he⟩

end CriticalFK.P1781
