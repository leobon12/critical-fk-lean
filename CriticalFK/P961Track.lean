import CriticalFK.P951

/-! P961: which original side positions are swallowed by which child. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P961
open I01 S03 S08 S48 P490 P656 P799

/-- The original positions `(side, height)` cut off by one step. Of the present side lists
(lengths `b`) exactly the first `n` entries are original. -/
def cutsOff (b n : SideLengths) : F14.Step → F14.Side → ℕ → Prop
  | .bridge s' j, s, h => s = s' ∧ b.get s - j ≤ h ∧ h < n.get s
  | .face _ _, _, _ => False

/-- The original positions cut off by the step number `i` of a word. -/
def cutsAt (b n : SideLengths) : List F14.Step → ℕ → F14.Side → ℕ → Prop
  | [], _, _, _ => False
  | a :: _, 0, s, h => cutsOff b n a s h
  | a :: as, i + 1, s, h =>
    match lengthStep b a with
    | none => False
    | some b' => cutsAt b' (clamp n b') as i s h

/-- Below the heights `n` the side lists are still the original ones. -/
def Agree (b₀ b : SlotFrame) (n : SideLengths) : Prop :=
  ∀ s h, h < n.get s → (b.sideList s)[h]? = (b₀.sideList s)[h]?

theorem lengths_get (b : SlotFrame) (s : F14.Side) :
    b.lengths.get s = (b.sideList s).length := by cases s <;> rfl

theorem clamp_get (n b : SideLengths) (s : F14.Side) :
    (clamp n b).get s = min (n.get s) (b.get s) := by cases s <;> rfl

theorem replace_get {b : SlotFrame} {s : F14.Side} {xs : List ℕ} {a : ℕ}
    (hx : ∀ h, h < xs.length → h < (b.sideList s).length → xs[h]? = (b.sideList s)[h]?)
    (t : F14.Side) (h : ℕ) (hc : h < ((b.replace s xs a).sideList t).length)
    (hb : h < (b.sideList t).length) :
    ((b.replace s xs a).sideList t)[h]? = (b.sideList t)[h]? := by
  cases s <;> cases t
  · exact hx h hc hb
  · rfl
  · rfl
  · exact hx h hc hb

theorem applySlot_get {b c : SlotFrame} {inst : SlotInstruction}
    (hs : applySlot b inst = some c) (t : F14.Side) (h : ℕ)
    (hc : h < (c.sideList t).length) (hb : h < (b.sideList t).length) :
    (c.sideList t)[h]? = (b.sideList t)[h]? := by
  have htake (xs : List ℕ) (m h : ℕ) (hm : h < (xs.take m).length) :
      (xs.take m)[h]? = xs[h]? := by
    simp only [List.length_take] at hm
    exact List.getElem?_take_of_lt (by omega)
  cases inst with
  | bridge s j paired =>
    change bridgeSlots b s j paired = some c at hs
    rw [P160.bridge_eq] at hs
    split_ifs at hs with hactive hlength
    simp only [Option.bind_eq_some_iff] at hs
    obtain ⟨d, hd, a, ha, hs⟩ := hs
    split_ifs at hs with hpaired
    cases hs
    exact replace_get (fun h hm _ => htake _ _ h hm) t h hc hb
  | face s degree replacement coincide =>
    change faceSlots b s degree replacement coincide = some c at hs
    rw [P160.face_eq] at hs
    split_ifs at hs with hactive hdegree hmono hgrow
    · simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨a, ha, hs⟩ := hs
      split_ifs at hs with htarget
      cases hs
      refine replace_get (fun h hm _ => ?_) t h hc hb
      rw [List.dropLast_eq_take] at hm ⊢
      exact htake _ _ h hm
    · simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨a, ha, hs⟩ := hs
      cases hs
      exact replace_get (fun h _ hm => List.getElem?_append_left hm) t h hc hb

/-- The boundary of the inside of a ring has no original slot. -/
theorem face_child_new {k : ℕ} {x : FiniteSample k} {z a} (ha : IsPeelEvent x z a)
    {eligible : List ℕ} (ho : OldBoundary eligible z.disk) {s runs}
    (hstep : a.step = .face s runs) : ∀ v ∈ a.child.boundary, v ∉ eligible := by
  obtain ⟨E, r, hr⟩ := valid_rooted ha.1
  rcases a with ⟨step, inst, C, Z⟩
  cases hstep
  obtain ⟨hz, hZ, hs, hl, hm⟩ := ha
  cases inst with
  | bridge => cases hm
  | face s' degree replacement coincide =>
    obtain ⟨rfl, rfl, hm, _⟩ := hm
    obtain ⟨hk, hsum, hper, e, he, hC, hR, _⟩ := hm
    have hJ := hr.join hz.1 he
    dsimp only at hsum hper hC
    have hper' : Z.disk.filling.1 + 2 =
        E.1 + ct (runWord s runs) true (runWord s runs).length := by
      rw [run_true, hr.per]; exact hper
    have H := run_RW C.filling.2 Z.disk.filling.2 s hk hsum.symm (by
      rw [valid_perimeter hz] at hper
      dsimp [SlotFrame.lengths, SideLengths.perimeter] at hper
      omega)
    intro v hv hve
    obtain ⟨_, _, d, _, hd⟩ := (boundary_mem C).mp hv
    have hslot := ho (e (.inl (.inl (.inl d)))) (by
      have hh := hC d
      rw [← hh, hd]; exact hve)
    have hslot' : Slot E.2 ((e.trans r.symm) (.inl (.inl (.inl d)))) := by
      have hh := reroot_slot hr.1.choose_spec
        (a := (e.trans r.symm) (.inl (.inl (.inl d))))
      refine hh.1 ?_
      rw [show r ((e.trans r.symm) (.inl (.inl (.inl d)))) = e (.inl (.inl (.inl d)))
        from r.apply_symm_apply _]
      exact hslot
    rcases face_slots H hJ hper' hslot' with hh | ⟨b, m, hh, _⟩
    · cases hh
    · cases hh

theorem mem_bridgeList (b : SlotFrame) (s : F14.Side) (j t : ℕ) :
    t ∈ bridgeList b s j ↔
      ∃ h, (b.sideList s).length - j ≤ h ∧ (b.sideList s)[h]? = some t := by
  have hm : t ∈ bridgeList b s j ↔
      t ∈ (b.sideList s).drop ((b.sideList s).length - j) := by
    cases s <;> simp only [bridgeList, List.mem_reverse]
  rw [hm, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_drop] at hi
    exact ⟨_, by omega, hi⟩
  · rintro ⟨h, hh, hi⟩
    refine ⟨h - ((b.sideList s).length - j), ?_⟩
    rw [List.getElem?_drop]
    convert hi using 2
    omega

/-- One step: the original slots on the boundary of the child. -/
theorem event_cuts {k : ℕ} {x : FiniteSample k} {z a} (ha : IsPeelEvent x z a)
    {rim : List ℕ} {b₀ : SlotFrame} {n : SideLengths}
    (ho : OldBoundary rim z.disk) (hn : SidePrefix rim z.frame n)
    (hg : Agree b₀ z.frame n) {t : ℕ} (ht : t ∈ rim) :
    t ∈ a.child.boundary ↔ ∃ s h, cutsOff z.frame.lengths n a.step s h ∧
      (b₀.sideList s)[h]? = some t := by
  cases hs : a.step with
  | face s runs =>
    simp only [cutsOff, false_and, exists_false, iff_false]
    exact fun hv => face_child_new ha ho hs t hv ht
  | bridge s j =>
    rw [bridgeBoundaries_of k x z a ha s j hs, mem_bridgeList]
    constructor
    · rintro ⟨h, hj, hh⟩
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hh
      have hhn : h < n.get s := ((hn s).2 h hlt).1 (heq ▸ ht)
      exact ⟨s, h, ⟨rfl, by rwa [lengths_get], hhn⟩, (hg s h hhn).symm.trans hh⟩
    · rintro ⟨s', h, ⟨rfl, hj, hhn⟩, hh⟩
      exact ⟨h, by rwa [lengths_get] at hj, (hg _ h hhn).trans hh⟩

theorem agree_after {k : ℕ} {x : FiniteSample k} {z a} (ha : IsPeelEvent x z a)
    {rim : List ℕ} {b₀ : SlotFrame} {n : SideLengths}
    (hn : SidePrefix rim z.frame n) (hg : Agree b₀ z.frame n) :
    Agree b₀ a.after.frame (clamp n a.after.frame.lengths) := by
  intro s h hh
  rw [clamp_get, lengths_get, lt_min_iff] at hh
  rw [← hg s h hh.1]
  exact applySlot_get ha.2.2.1 s h hh.2 (hh.1.trans_le (hn s).1)

theorem trace_cuts {k : ℕ} (x : FiniteSample k) {rim : List ℕ} {b₀ : SlotFrame}
    {t : ℕ} (ht : t ∈ rim) (fuel : ℕ) (z : PeelState (ST1.representative x.1.1))
    (n : SideLengths) (ho : OldBoundary rim z.disk) (hn : SidePrefix rim z.frame n)
    (hg : Agree b₀ z.frame n) (i : ℕ) :
    (∃ ev, (peelTrace x fuel z)[i]? = some ev ∧ t ∈ ev.child.boundary) ↔
      ∃ s h, cutsAt z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i s h ∧
        (b₀.sideList s)[h]? = some t := by
  induction fuel generalizing z n i with
  | zero => simp [peelTrace, cutsAt]
  | succ fuel ih =>
    cases hs : nextPeel x z with
    | none => simp [peelTrace, hs, cutsAt]
    | some a =>
      have ha := nextPeel_some hs
      cases i with
      | zero =>
        simpa only [peelTrace, hs, List.getElem?_cons_zero, Option.some.injEq,
          exists_eq_left', List.map_cons, cutsAt] using event_cuts ha ho hn hg ht
      | succ i =>
        simpa only [peelTrace, hs, List.getElem?_cons_succ, List.map_cons, cutsAt,
          ha.2.2.2.1] using ih a.after _ (oldBoundary_after ha ho)
            (P951.Gap2_of k x z a ha rim n ho hn) (agree_after ha hn hg) i

end CriticalFK.P961

#print axioms CriticalFK.P961.trace_cuts
