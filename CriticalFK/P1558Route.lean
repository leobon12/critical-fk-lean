import CriticalFK.P1558Switch
import CriticalFK.P955Geometry
import CriticalFK.P843Birth
import CriticalFK.P659Directions

/-! P1558: the trace of the query contains the rest of the route towards `g`, from every state
through which the trace of an inherited caller passes while `g` is on its disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1558
open I01 S03 S08 P656 P659 P1291 P843

variable {k : ℕ} {x : FiniteSample k}

/-- The trace `T` ends with a route towards `g` in the disk `D` from the active slot `u`. -/
def Run (T : List (PeelEvent (ST1.representative x.1.1))) (D : EmbeddedDisk (ST1.representative x.1.1))
    (u g : ℕ) : Prop :=
  ∃ pre fuel, ∃ z' : PeelState (ST1.representative x.1.1), T = pre ++ peelTrace x fuel z' ∧
    Fintype.card (DiskDart z'.disk.filling.2) < fuel ∧ z'.Valid ∧ Located z'.disk ∧
    DiskRel Eq D z'.disk ∧ z'.disk.blue = D.blue ∧ z'.frame.target = g ∧ z'.frame.active = u

/-- Same step, same detached disk (its anchor may differ). -/
def Twin (a a' : PeelEvent (ST1.representative x.1.1)) : Prop :=
  a.step = a'.step ∧ DiskRel Eq a.child a'.child ∧ a'.child.blue = a.child.blue

theorem same_boundary {D E : EmbeddedDisk (ST1.representative x.1.1)} (h : DiskRel Eq D E) :
    D.boundary = E.boundary := by
  have := DiskRel.boundary (φ := id) (fun a b (e : a = b) => by rw [e]; rfl) h
  simpa using this.symm

theorem run_step {T : List (PeelEvent (ST1.representative x.1.1))} {z : PeelState (ST1.representative x.1.1)}
    {g : ℕ} (hR : Run T z.disk z.frame.active g) (hl : Located z.disk) {f : SlotFrame}
    {b : PeelEvent (ST1.representative x.1.1)} (hb : IsPeelEvent x ⟨z.disk, f⟩ b)
    (hf : f.target = g) (hfa : f.active = z.frame.active) :
    ∃ b' ∈ T, Twin b b' ∧ Run T b.after.disk b.after.frame.active g := by
  obtain ⟨pre, fuel, z', hT, hc, hv, hl', hD, hbl, ht, ha⟩ := hR
  have hfr : f = z'.frame := frame_unique (z := ⟨z.disk, f⟩) hb.1 hv (same_boundary hD)
    (hfa.trans ha.symm) (hf.trans ht.symm)
  have hS : StateRel (P955.sameAcross x) ⟨z.disk, f⟩ z' :=
    ⟨hD, by rw [← hfr]; simp [P955.sameAcross, frameMap]⟩
  obtain ⟨c, hc'⟩ := event_exists_transfer _ (z := ⟨z.disk, f⟩) hl hl'.toPlaced hv hS hb
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases hq : nextPeel x z' with
    | none => exact (nextPeel_none hq ⟨c, hc'⟩).elim
    | some b' =>
      have hb' := nextPeel_some hq
      obtain ⟨e1, e2, e3, e4, e5⟩ := events_color_related (P955.sameAcross x) (z := ⟨z.disk, f⟩) hl hl' hS
        (twist := false) (by simpa using hbl) hb hb'
      have hT' : T = (pre ++ [b']) ++ peelTrace x fuel b'.after := by
        rw [hT]; simp [peelTrace, hq]
      refine ⟨b', by rw [hT']; simp, ⟨e1, e2, by simpa using e4⟩, pre ++ [b'], fuel, b'.after, hT',
        by have := event_smaller hb'; omega, hb'.2.1, (event_located hl' hb').2, e3.1, by simpa using e5, ?_, ?_⟩
      · rw [P656.applySlot_target hb'.2.2.1, ht]
      · rw [e3.2]; simp [P955.sameAcross, frameMap]

/-- The target stays with the survivor of the step `a`. -/
theorem run_stay {T : List (PeelEvent (ST1.representative x.1.1))} {z : PeelState (ST1.representative x.1.1)}
    {g : ℕ} (hR : Run T z.disk z.frame.active g) (hl : Located z.disk) {a} (ha : IsPeelEvent x z a)
    (h0 : g ∈ z.disk.boundary) (h1 : g ∈ a.after.disk.boundary) (h1' : g ≠ a.after.frame.active) :
    (∃ a' ∈ T, Twin a a') ∧ Run T a.after.disk a.after.frame.active g := by
  have h0' : g ≠ z.frame.active := by
    rintro rfl
    obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 h1
    exact (event_removes ha).2 d hd
  obtain ⟨f, f', h2, h3, h4, h5⟩ := stay_event ha h0 h0' h1 h1'
  obtain ⟨b', hb', ht, hr⟩ := run_step hR hl h5 h2 h3
  exact ⟨⟨b', hb', ht⟩, by dsimp only at hr; rwa [h4] at hr⟩

/-- The target goes into the disk detached by the bridge `a`. -/
theorem run_switch {T : List (PeelEvent (ST1.representative x.1.1))} {z : PeelState (ST1.representative x.1.1)}
    {g u : ℕ} (hR : Run T z.disk z.frame.active g) (hl : Located z.disk) {a} (ha : IsPeelEvent x z a)
    (h0 : g ∈ z.disk.boundary) (h1 : g ∈ a.child.boundary) {s j} (hs : a.step = .bridge s j)
    (hu : Goes x a u) (hgu : g ≠ u) : Run T a.child u g := by
  obtain ⟨f, f', b, h2, h3, h4, h5, h6⟩ := switch_event ha h0 h1 hs (hu z s j ha hs) hgu
  obtain ⟨-, -, -, hr⟩ := run_step hR hl h4 h2 h3
  rw [h5] at hr
  dsimp only at hr
  rwa [h6] at hr

theorem trace_avoids (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)} {t : ℕ} {e}
    (h : Avoids z.disk t) (he : e ∈ peelTrace x fuel z) : Avoids e.child t ∧ Avoids e.after.disk t := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at he
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at he
    | some b =>
      have hb := event_avoids (nextPeel_some hn) h
      simp only [peelTrace, hn, List.mem_cons] at he
      rcases he with rfl | he
      · exact hb
      · exact ih hb.2 he

theorem trace_removes (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)} {e}
    (he : e ∈ peelTrace x fuel z) : Avoids e.child z.frame.active ∧ Avoids e.after.disk z.frame.active := by
  cases fuel with
  | zero => simp [peelTrace] at he
  | succ fuel =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at he
    | some b =>
      have hb := event_removes (nextPeel_some hn)
      simp only [peelTrace, hn, List.mem_cons] at he
      rcases he with rfl | he
      · exact hb
      · exact trace_avoids fuel hb.2 he

theorem has_dart {D : EmbeddedDisk (ST1.representative x.1.1)} {t : ℕ} (h : ¬ Avoids D t) :
    ∃ d ∈ Set.range D.dart, sideNumber d = t := by
  unfold Avoids at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  exact ⟨_, ⟨a, rfl⟩, ha⟩

theorem not_avoids {D : EmbeddedDisk (ST1.representative x.1.1)} {t : ℕ} (h : t ∈ D.boundary) :
    ¬ Avoids D t := fun h' => by
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 h
  exact h' d hd

/-- **Along one trace** the query follows up to every step whose child or survivor still has the dart `g`. -/
theorem walk {T : List (PeelEvent (ST1.representative x.1.1))} {g : ℕ} (fuel : ℕ) :
    ∀ {z : PeelState (ST1.representative x.1.1)}, Located z.disk → g ∈ z.disk.boundary →
      Run T z.disk z.frame.active g → ∀ {e}, e ∈ peelTrace x fuel z →
      ¬ (Avoids e.child g ∧ Avoids e.after.disk g) →
      ∃ y : PeelState (ST1.representative x.1.1), IsPeelEvent x y e ∧ Located y.disk ∧
        g ∈ y.disk.boundary ∧ Run T y.disk y.frame.active g := by
  induction fuel with
  | zero => intro z _ _ _ e he; simp [peelTrace] at he
  | succ fuel ih =>
    intro z hl hg hR e he hno
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at he
    | some b =>
      have hb := nextPeel_some hn
      simp only [peelTrace, hn, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨z, hb, hl, hg, hR⟩
      · have h1 : g ∈ b.after.disk.boundary :=
          (P1343.step_keep hb hg).2 (has_dart fun h => hno (trace_avoids fuel h he))
        have h2 : g ≠ b.after.frame.active := fun h => hno (h ▸ trace_removes fuel he)
        exact ih (event_located hl hb).2 h1 (run_stay hR hl hb hg h1 h2).2 he hno

end CriticalFK.P1558
