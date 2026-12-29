import CriticalFK.P1558Route

/-! P1558: along a chain of inherited callers the query makes the same steps, as long as its target
is on the survivor and not active. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1558
open I01 S03 S08 P656 P659 P1291 P843

variable {k : ℕ} {x : FiniteSample k}

/-- The trace of a caller as a trace of states. -/
theorem caller_state {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {e}
    (he : e ∈ callerTrace x c) : ∃ (fuel : ℕ) (f : SlotFrame), f.active = c.active ∧
      callerTrace x c = peelTrace x fuel ⟨c.disk, f⟩ := by
  unfold callerTrace at he ⊢
  cases ht : c.target x with
  | none => simp [ht] at he
  | some t =>
    refine ⟨_, _, ?_, rfl⟩
    have hp := target_perimeter hc (by simp [ht])
    exact frameAt_active _ (by rw [boundary_length]; exact hc.2.2.resolve_right (by omega))

/-- The terminal survivor keeps the last state. -/
theorem terminal_state {c h : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c)
    (hh : terminalCaller x c = some h) : (h.disk = c.disk ∧ h.active = c.active) ∨
      ∃ a ∈ callerTrace x c, h.disk = a.after.disk ∧ h.active = a.after.frame.active := by
  have hact {D : EmbeddedDisk (ST1.representative x.1.1)} {u : ℕ} (hu : u ∈ D.boundary) :
      D.boundary[D.boundary.idxOf u]?.getD 0 = u := by rw [List.getElem?_idxOf hu]; rfl
  unfold terminalCaller at hh
  cases ht : c.target x with
  | none => simp [ht] at hh
  | some t =>
    have hp := target_perimeter hc (by simp [ht])
    simp only [ht, bind, Option.bind] at hh
    cases hl : (callerTrace x c).getLast? with
    | none =>
      simp only [hl, Option.map_none, Option.getD_none] at hh
      split_ifs at hh; cases hh
      exact .inl ⟨rfl, hact (hc.active (by omega))⟩
    | some a =>
      simp only [hl, Option.map_some, Option.getD_some] at hh
      split_ifs at hh; cases hh
      have ha := last_event hl
      obtain ⟨fuel, f, -, hT⟩ := caller_state hc ha
      obtain ⟨y, hy⟩ := trace_event _ _ (hT ▸ ha)
      exact .inr ⟨a, ha, rfl, hact (valid_active hy.2.1)⟩

theorem children_cases {c h : FanCaller (ST1.representative x.1.1)} (hh : h ∈ callerChildren x c) :
    (∃ a ∈ callerTrace x c, h = detachedCaller x c a) ∨ terminalCaller x c = some h := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at hh
  rcases hh with ⟨a, ha, rfl⟩ | hh
  exacts [.inl ⟨a, ha, rfl⟩, .inr hh]

theorem child_gone {c h : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c)
    (hh : h ∈ callerChildren x c) : (∀ t, Avoids c.disk t → Avoids h.disk t) ∧
      (Avoids h.disk c.active ∨ h.active = c.active) := by
  rcases children_cases hh with ⟨a, ha, rfl⟩ | hh
  · obtain ⟨fuel, f, hf, hT⟩ := caller_state hc ha
    rw [P505.detachedCaller_disk]
    exact ⟨fun t ht => (trace_avoids fuel (z := ⟨c.disk, f⟩) ht (hT ▸ ha)).1,
      .inl (hf ▸ (trace_removes fuel (hT ▸ ha)).1)⟩
  · rcases terminal_state hc hh with ⟨h1, h2⟩ | ⟨a, ha, h1, -⟩
    · exact ⟨fun t ht => h1 ▸ ht, .inr h2⟩
    · obtain ⟨fuel, f, hf, hT⟩ := caller_state hc ha
      rw [h1]
      exact ⟨fun t ht => (trace_avoids fuel (z := ⟨c.disk, f⟩) ht (hT ▸ ha)).2,
        .inl (hf ▸ (trace_removes fuel (hT ▸ ha)).2)⟩

/-- A step anywhere below c has lost the active slot of c. -/
theorem below (b : List ℕ) : ∀ {c c' : FanCaller (ST1.representative x.1.1)}, CallerValid c →
    descendCaller x c b = some c' → ∀ {e}, e ∈ callerTrace x c' →
    (∀ t, Avoids c.disk t → Avoids e.after.disk t) ∧ Avoids e.after.disk c.active := by
  induction b with
  | nil =>
    intro c c' hc h e he
    cases h
    obtain ⟨fuel, f, hf, hT⟩ := caller_state hc he
    exact ⟨fun t ht => (trace_avoids fuel (z := ⟨c.disk, f⟩) ht (hT ▸ he)).2,
      hf ▸ (trace_removes fuel (hT ▸ he)).2⟩
  | cons i b ih =>
    intro c c' hc h e he
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    have hm := List.mem_of_getElem? hd
    obtain ⟨h1, h2⟩ := child_gone hc hm
    obtain ⟨h3, h4⟩ := ih (child_valid hc hm) h he
    refine ⟨fun t ht => h3 t (h1 t ht), ?_⟩
    rcases h2 with h2 | h2
    exacts [h3 _ h2, h2 ▸ h4]

theorem Chain.tail {c d : FanCaller (ST1.representative x.1.1)} {i : ℕ} {b : S12.Address}
    (h : Chain x c (i :: b)) (hd : (callerChildren x c)[i]? = some d) : Chain x d b := by
  intro a m ha f e hf he
  refine h (i :: a) m ?_ f e ?_ he
  · rw [List.cons_append, List.cons_prefix_cons]; exact ⟨rfl, ha⟩
  · simp only [descendCaller, hd, Option.bind_some]; exact hf

/-- **The switch lemma.** The trace `T` of the query contains a twin of the step e. -/
theorem follow {T : List (PeelEvent (ST1.representative x.1.1))} {g : ℕ} (b : List ℕ) :
    ∀ {c c' : FanCaller (ST1.representative x.1.1)}, CallerValid c → Located c.disk →
    Run T c.disk c.active g → g ∈ c.disk.boundary → Chain x c b → descendCaller x c b = some c' →
    ∀ {e}, e ∈ callerTrace x c' → g ∈ e.after.disk.boundary → g ≠ e.after.frame.active →
    ∃ a' ∈ T, Twin e a' := by
  induction b with
  | nil =>
    intro c c' hc hl hR hg _ h e he h1 h2
    cases h
    obtain ⟨fuel, f, hf, hT⟩ := caller_state hc he
    obtain ⟨y, hy, hyl, hyg, hyR⟩ := walk fuel (z := ⟨c.disk, f⟩) hl hg (by dsimp only; rwa [hf])
      (hT ▸ he) (fun h => not_avoids h1 h.2)
    exact (run_stay hyR hyl hy hyg h1 h2).1
  | cons i b ih =>
    intro c c' hc hl hR hg hch h e he h1 h2
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    have hm := List.mem_of_getElem? hd
    have hdv := child_valid hc hm
    have hdl := child_located hl hm
    obtain ⟨hfr, hgo⟩ := hch [] i (by simp) c d rfl hd
    obtain ⟨b1, b2⟩ := below b hdv h he
    have hno : ¬ Avoids d.disk g := fun h => not_avoids h1 (b1 g h)
    have hne : g ≠ d.active := fun h => not_avoids h1 (h ▸ b2)
    have key : Run T d.disk d.active g ∧ g ∈ d.disk.boundary := by
      rcases children_cases hm with ⟨a, ha, hda⟩ | ht
      · have hdd : d.disk = a.child := by rw [hda, P505.detachedCaller_disk]
        rw [hdd] at hno ⊢
        obtain ⟨fuel, f, hf, hT⟩ := caller_state hc ha
        obtain ⟨y, hy, hyl, hyg, hyR⟩ := walk fuel (z := ⟨c.disk, f⟩) hl hg (by dsimp only; rwa [hf])
          (hT ▸ ha) (fun h => hno h.1)
        have hgc := (P1343.step_keep hy hyg).1 (has_dart hno)
        refine ⟨?_, hgc⟩
        cases hs : a.step with
        | face s runs => rw [hda, detached_face_fresh x c a s runs hs] at hfr; cases hfr
        | bridge s j => exact run_switch hyR hyl hy hyg hgc hs (hgo a ha hda) hne
      · rcases terminal_state hc ht with ⟨e1, e2⟩ | ⟨a, ha, e1, e2⟩
        · rw [e1, e2]; exact ⟨hR, hg⟩
        · rw [e1] at hno ⊢
          rw [e2] at hne ⊢
          obtain ⟨fuel, f, hf, hT⟩ := caller_state hc ha
          obtain ⟨y, hy, hyl, hyg, hyR⟩ := walk fuel (z := ⟨c.disk, f⟩) hl hg (by dsimp only; rwa [hf])
            (hT ▸ ha) (fun h => hno h.2)
          have hgc := (P1343.step_keep hy hyg).2 (has_dart hno)
          exact ⟨(run_stay hyR hyl hy hyg hgc hne).2, hgc⟩
    exact ih hdv hdl key.1 key.2 (hch.tail hd) h he h1 h2

end CriticalFK.P1558
