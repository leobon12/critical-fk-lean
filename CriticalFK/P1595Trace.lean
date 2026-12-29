import CriticalFK.P1595Walk

/-! P1595: the trace of one caller is a chain of steps; where its pieces, its rings and its target lie. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14 P952

variable {k : ℕ} {x : FiniteSample k}

theorem event_cut {z : PeelState (ST1.representative x.1.1)} {E : Filling} {r} (hr : Rooted z E r)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    ∃ (F : Filling) (r' : DiskDart F.2 ≃ DiskDart a.after.disk.filling.2), Cut ⟨E, z.disk.dart ∘ r⟩ a.step (pictOf a.child) ⟨F, a.after.disk.dart ∘ r'⟩ ∧
      Rooted a.after F r' := by
  obtain ⟨L⟩ := event_lift hr ha
  refine ⟨L.filling, L.rootMap, ⟨⟨z.frame.lengths, a.after.frame.lengths,
    hr.per.trans (valid_perimeter ha.1), ha.2.2.2.1⟩, L.childMap, L.restMap, L.attach, ?_, ?_⟩, L.rooted⟩
  · funext b; exact (L.child_eq b).symm
  · funext b; exact (L.rest_eq b).symm

/-- A set of darts which contains whole loops. -/
def Whole {n : ℕ+} {M : ST1.Decorated n} (S : Set (TutteSide M)) : Prop :=
  ∀ t u, .inl t ∈ S → physicalLoopKey M t = physicalLoopKey M u → .inl u ∈ S

theorem located_wholeSet {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D) :
    Whole (range D.dart) := by
  rintro t u ⟨a, ha⟩ he
  exact P804.located_whole h ha he

theorem rng_comp {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {E : Filling}
    (r : DiskDart E.2 ≃ DiskDart D.filling.2) : rng (⟨E, D.dart ∘ r⟩ : Pict M) = range D.dart :=
  r.surjective.range_comp D.dart

/-- The survivor after the steps in the form of the codes. -/
def restOf {n : ℕ+} {M : ST1.Decorated n} (tr : List (PeelEvent M)) (D : Filling) : Filling :=
  (tr.getLast?.map (·.after.pointedDisk.filling)).getD D

theorem trace_walk (fuel : ℕ) : ∀ (z : PeelState (ST1.representative x.1.1)) (L : ℕ) (E : Filling)
    (r : DiskDart E.2 ≃ DiskDart z.disk.filling.2),
    Located z.disk → Rooted z E r → ∃ l Q,
      Walk ⟨E, z.disk.dart ∘ r⟩ (((peelTrace x fuel z).take L).map (·.step)) l Q ∧
      l.map (·.2) = ((peelTrace x fuel z).take L).map (fun e => pictOf e.child) ∧
      restOf ((peelTrace x fuel z).take L) E = Q.1 ∧
      (∀ (i : ℕ) (p : Pict (ST1.representative x.1.1) × Pict (ST1.representative x.1.1)) (a : Step), l[i]? = some p → (((peelTrace x fuel z).take L).map (·.step))[i]? = some a →
        P480.Fits (dirOf x.2 (loopAt p.1)) a) ∧
      ∀ p ∈ l, Whole (rng p.1) ∧ Whole (rng p.2) ∧ ∀ d, diskCrossed p.1.1.2 d → ∃ t, p.1.2 d = .inl t := by
  have hnil : ∀ (z : PeelState (ST1.representative x.1.1)) (E : Filling)
      (r : DiskDart E.2 ≃ DiskDart z.disk.filling.2), ∃ l Q,
      Walk (⟨E, z.disk.dart ∘ r⟩ : Pict (ST1.representative x.1.1)) [] l Q ∧
      l.map (·.2) = [] ∧ E = Q.1 ∧
      (∀ (i : ℕ) (p : Pict (ST1.representative x.1.1) × Pict (ST1.representative x.1.1)) (a : Step), l[i]? = some p → ([] : List Step)[i]? = some a → P480.Fits (dirOf x.2 (loopAt p.1)) a) ∧
      ∀ p ∈ l, Whole (rng p.1) ∧ Whole (rng p.2) ∧ ∀ d, diskCrossed p.1.1.2 d → ∃ t, p.1.2 d = .inl t :=
    fun z E r => ⟨[], _, .nil _, rfl, rfl, by simp, by simp⟩
  induction fuel with
  | zero => intro z L E r _ _; simpa [peelTrace, restOf] using hnil z E r
  | succ fuel ih =>
    intro z L E r hz hr
    cases hn : nextPeel x z with
    | none => simpa [peelTrace, hn, restOf] using hnil z E r
    | some a =>
      cases L with
      | zero => simpa [restOf] using hnil z E r
      | succ L =>
        have ha := nextPeel_some hn
        obtain ⟨F, r', hc, hr'⟩ := event_cut hr ha
        obtain ⟨hl1, hl2⟩ := event_located hz ha
        obtain ⟨l, Q, h1, h2, h3, h4, h5⟩ := ih a.after L F r' hl2 hr'
        refine ⟨(⟨E, z.disk.dart ∘ r⟩, pictOf a.child) :: l, Q, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [peelTrace, hn, List.take_succ_cons, List.map_cons]
          exact .cons hc h1
        · simp only [peelTrace, hn, List.take_succ_cons, List.map_cons, h2]
        · simp only [peelTrace, hn, List.take_succ_cons]
          rw [← h3]
          have hp : a.after.pointedDisk.filling = F := P1713.pointed_eq ha.2.1 hr'
          simp only [restOf, List.getLast?_cons, Option.map_some, Option.getD_some]
          cases hg : ((peelTrace x fuel a.after).take L).getLast? with
          | none => simpa [hg] using hp
          | some b => simp
        · intro i p b hp hb
          simp only [peelTrace, hn, List.take_succ_cons, List.map_cons] at hb
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hb
            subst hp hb
            exact event_fits (y := x.1) (u := x.2) hz hr ha
          | succ i =>
            simp only [List.getElem?_cons_succ] at hp hb
            exact h4 i p b hp hb
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · refine ⟨?_, located_wholeSet hl1, ?_⟩
            · rw [rng_comp]; exact located_wholeSet hz
            · intro d hd
              exact (hz.cross _).1 ((hr.1.choose_spec.2.2.2.1 d).1 hd)
          · exact h5 p hp

/-- Where the parts of a chain lie. -/
theorem Walk.sub {n : ℕ+} {M : ST1.Decorated n} {P Q : Pict M} {w l} (h : Walk P w l Q)
    (hP : Function.Injective P.2) : ∀ p ∈ l, rng p.1 ⊆ rng P ∧ rng p.2 ⊆ rng P := by
  induction h with
  | nil => simp
  | cons h hw ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h.images hP
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨subset_rfl, h2⟩
    · exact ⟨(ih h1 p hp).1.trans h3, (ih h1 p hp).2.trans h3⟩

theorem Walk.ring {n : ℕ+} {M : ST1.Decorated n} {P Q : Pict M} {w l} (h : Walk P w l Q)
    (hP : Function.Injective P.2)
    (hc : ∀ p ∈ l, ∀ d, diskCrossed p.1.1.2 d → ∃ t, p.1.2 d = .inl t) :
    ∀ (i : ℕ) (p : Pict M × Pict M) (s : Side) (runs : List ℕ), l[i]? = some p → w[i]? = some (Step.face s runs) →
      ∃ t, loopAt p.1 = physicalLoopKey M t ∧ Sum.inl t ∈ rng p.1 ∧ (∀ q ∈ l, Sum.inl t ∉ rng q.2) ∧
        ∀ (j : ℕ) (q : Pict M × Pict M), i < j → l[j]? = some q → Sum.inl t ∉ rng q.1 := by
  induction h with
  | nil => simp
  | @cons P a C R w l Q h hw ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h.images hP
    have hsub := hw.sub h1
    intro i p s runs hp ha
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ha
      subst hp ha
      obtain ⟨d, hd, hd2, hd3, hd4⟩ := h.ring hP
      obtain ⟨t, ht⟩ := hc _ List.mem_cons_self d hd2
      rw [ht] at hd hd3 hd4
      refine ⟨t, hd, ⟨d, ht⟩, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hd3
        · exact fun hh => hd4 ((hsub q hq).2 hh)
      · intro j q hj hq
        obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        exact fun hh => hd4 ((hsub q (List.mem_of_getElem? (by simpa using hq))).1 hh)
    | succ i =>
      simp only [List.getElem?_cons_succ] at hp ha
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ih h1 (fun p hp => hc p (List.mem_cons_of_mem _ hp)) i p s runs hp ha
      refine ⟨t, ht1, ht2, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact fun hh => Set.disjoint_left.1 h4 hh ((hsub p (List.mem_of_getElem? hp)).1 ht2)
        · exact ht3 q hq
      · intro j q hj hq
        obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        exact ht4 j q (by omega) (by simpa using hq)

/-- The target is never cut off. -/
theorem trace_misses_target (fuel : ℕ) : ∀ {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)}, a ∈ peelTrace x fuel z →
    ∀ b, sideNumber (a.child.dart b) ≠ z.frame.target := by
  induction fuel with
  | zero => intro z a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z a ha b
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some e =>
      have he := nextPeel_some hn
      have ht : e.after.frame.target = z.frame.target := applySlot_target he.2.2.1
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · intro hb
        have hm : a.after.frame.target ∈ a.after.disk.boundary := by
          obtain ⟨i, hi⟩ := he.2.1.2.2
          rw [← List.mem_rotate (n := i), ← hi]
          simp [SlotFrame.slots]
        obtain ⟨j, -, d, -, hd⟩ := (boundary_mem _).1 hm
        exact (P804.event_images he).1 b d (sideNumber_injective (hb.trans (ht.symm.trans hd.symm)))
      · rw [← ht]; exact ih ha b

theorem caller_misses_target {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {t : ℕ}
    (ht : c.target x = some t) {a} (ha : a ∈ callerTrace x c) (b) : sideNumber (a.child.dart b) ≠ t := by
  have hm := hc.2.1 t (target_spec ht).1
  rw [callerTrace, ht] at ha
  have h := trace_misses_target _ ha b
  have hl := List.idxOf_lt_length_iff.2 hm
  dsimp only at h
  rw [frameAt_target _ hl] at h
  rwa [List.getElem?_idxOf hm] at h

/-- **One caller**: its first L steps are a chain from its disk, rooted at its source. -/
theorem caller_walk {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) (hl : Located c.disk) (L : ℕ) :
    ∃ (E : Filling) (r : DiskDart E.2 ≃ DiskDart c.disk.filling.2) (l : List (Pict _ × Pict _)) (Q : Pict _), IsReroot E c.disk.filling c.sourceIndex r ∧
      Walk ⟨E, c.disk.dart ∘ r⟩ (((callerTrace x c).take L).map (·.step)) l Q ∧
      l.map (·.2) = ((callerTrace x c).take L).map (fun e => pictOf e.child) ∧
      restOf ((callerTrace x c).take L) E = Q.1 ∧
      (∀ (i : ℕ) (p : Pict (ST1.representative x.1.1) × Pict (ST1.representative x.1.1)) (a : Step), l[i]? = some p → (((callerTrace x c).take L).map (·.step))[i]? = some a →
        P480.Fits (dirOf x.2 (loopAt p.1)) a) ∧
      ∀ p ∈ l, Whole (rng p.1) ∧ Whole (rng p.2) ∧ ∀ d, diskCrossed p.1.1.2 d → ∃ t, p.1.2 d = .inl t := by
  obtain ⟨E, r, hr⟩ := P480.rer_exists c.sourceIndex c.disk.filling
  cases ht : c.target x with
  | none =>
    refine ⟨E, r, [], ⟨E, c.disk.dart ∘ r⟩, hr, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [callerTrace, ht, List.take_nil, List.map_nil]
    · exact .nil _
    · rfl
    · simp
    · simp
  | some t =>
    obtain ⟨l, Q, h⟩ := trace_walk (6 * (k + 1) + 1) _ L E r hl (caller_initial_root hc ht hr)
    refine ⟨E, r, l, Q, hr, ?_⟩
    simp only [callerTrace, ht, routeTrace]
    exact h

end CriticalFK.P1595
