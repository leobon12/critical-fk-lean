import CriticalFK.P1172Turn
import CriticalFK.P911Node
import CriticalFK.P489Only

/-! P1172, one caller: the unrevealed disk of the explorer after `j` steps is the survivor after `j` steps of the exploration of the source-rooted
disk, with the same sides (`survivor`); so the sets of sides of a caller are sets of darts of this disk: `callerDarts : CallerDarts`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1172
open S48 I01 S03 S08 P656 P660

variable {k : ℕ} {x : FiniteSample k}

/-- `P911.fit_run` with the survivor after `j` steps. -/
theorem survivor_run (j : ℕ) : ∀ (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)), z.Valid →
    ∀ (D : Filling) (T : Piece D) (r : DiskDart T.filling.2 ≃ DiskDart z.disk.filling.2), Rooted z T.filling r →
    ∀ f : DiskDart D.2 → TutteSide (ST1.representative x.1.1), (∀ b, f (T.dart b) = z.disk.dart (r b)) →
    ∀ y, (if j = 0 then some z else ((peelTrace x fuel z)[j - 1]?).map (·.after)) = some y →
      j ≤ (peelTrace x fuel z).length ∧ (∀ ev, (peelTrace x fuel z)[j]? = some ev → IsPeelEvent x y ev) ∧
      ∃ l E, ∃ ρ : DiskDart E.filling.2 ≃ DiskDart y.disk.filling.2,
        Run D T z.frame.lengths (((peelTrace x fuel z).map (·.step)).take j) l ∧ l.getLast? = some E ∧ Rooted y E.filling ρ ∧
        ∀ b, f (E.dart b) = y.disk.dart (ρ b) := by
  induction j with
  | zero =>
    intro fuel z hz D T r hr f he y hy
    obtain rfl : z = y := by simpa using hy
    refine ⟨Nat.zero_le _, fun ev hev => ?_, [T], T, r, ?_, rfl, hr, he⟩
    · cases fuel with
      | zero => simp [peelTrace] at hev
      | succ fuel =>
        cases hn : nextPeel x z with
        | none => simp [peelTrace, hn] at hev
        | some a =>
          simp only [peelTrace, hn, List.getElem?_cons_zero, Option.some.injEq] at hev
          exact hev ▸ nextPeel_some hn
    · rw [List.take_zero]; exact Run.stop T _ (hr.per.trans (valid_perimeter hz))
  | succ j ih =>
    intro fuel z hz D T r hr f he y hy
    cases fuel with
    | zero => simp [peelTrace] at hy
    | succ fuel =>
      cases hn : nextPeel x z with
      | none => simp [peelTrace, hn] at hy
      | some a =>
        have ha := nextPeel_some hn
        obtain ⟨L⟩ := event_lift hr ha
        let C : Piece T.filling := ⟨a.child.filling, L.childMap⟩
        let R : Piece T.filling := ⟨L.filling, L.restMap⟩
        have hA : P480.FAttach T.filling a.step C.filling R.filling := ⟨C, R, rfl, rfl, L.attach⟩
        have hrest : ∀ b, f ((T.under R).dart b) = a.after.disk.dart (L.rootMap b) := fun b =>
          (he (L.restMap b)).trans (L.rest_eq b)
        have hy' : (if j = 0 then some a.after else ((peelTrace x fuel a.after)[j - 1]?).map (·.after)) = some y := by
          cases j with
          | zero => simpa [peelTrace, hn] using hy
          | succ j => simpa [peelTrace, hn] using hy
        obtain ⟨h1, h2, l, E, ρ, h3, h4, h5, h6⟩ := ih fuel a.after ha.2.1 D (T.under R) L.rootMap L.rooted f hrest y hy'
        refine ⟨by simpa [peelTrace, hn] using h1, fun ev hev => h2 ev (by simpa [peelTrace, hn] using hev), T.under C :: l, E, ρ, ?_, ?_, h5, h6⟩
        · simpa only [peelTrace, hn, List.map_cons, List.take_succ_cons] using
            Run.step T z.frame.lengths a.after.frame.lengths a.step _ l C R (hr.per.trans (valid_perimeter hz)) ha.2.2.2.1 hA.child L.attach h3
        · cases l with
          | nil => simp at h4
          | cons b l => simpa using h4

/-- **The survivor of a caller.** -/
theorem survivor {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {E : FDisk}
    {r : DiskDart E.1.2 ≃ DiskDart c.disk.filling.2} (hr : IsReroot E.1 c.disk.filling c.sourceIndex r)
    {l₀ : List (Piece E.1)} (h : Explores E (callerSplit x c) (callerSteps x c) l₀) {j : ℕ} {y} (hy : stateOf x c j = some y) :
    j ≤ (callerTrace x c).length ∧ ∃ P, ∃ ρ : DiskDart P.filling.2 ≃ DiskDart y.disk.filling.2,
      Survives E (callerSplit x c) (callerSteps x c) j P ∧ (∀ b, c.disk.dart (r (P.dart b)) = y.disk.dart (ρ b)) ∧
      ∀ ev, (callerTrace x c)[j]? = some ev → IsPeelEvent x y ev ∧ Rooted y P.filling ρ := by
  cases ht : c.target x with
  | none =>
    have h0 : callerTrace x c = [] := by simp [callerTrace, ht]
    have hs : callerSteps x c = [] := by simp [callerSteps, h0]
    unfold stateOf at hy
    split_ifs at hy with hj
    · obtain rfl := Option.some.inj hy
      subst hj
      refine ⟨Nat.zero_le _, wholePiece E.1, r, ⟨l₀, ?_, ?_⟩, fun _ => rfl, fun ev hev => by simp [h0] at hev⟩
      · simpa [hs] using h.2.2.1
      · have h1 := h.2.2.1
        rw [hs] at h1
        cases h1; rfl
    · simp [h0] at hy
  | some t =>
    let z : PeelState (ST1.representative x.1.1) := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z := by simp only [callerTrace, ht, routeTrace, z]
    have hs : callerSplit x c = z.frame.lengths := by simp only [callerSplit, ht, Option.getD_some, z]
    have hy' : (if j = 0 then some z else ((peelTrace x (6 * (k + 1) + 1) z)[j - 1]?).map (·.after)) = some y := by
      rw [← htr, ← hy]; simp only [stateOf, ht, Option.getD_some, z]
    obtain ⟨h1, h2, l, P, ρ, h3, h4, h5, h6⟩ := survivor_run (x := x) j (6 * (k + 1) + 1) z (caller_initial hc ht) E.1 (wholePiece E.1) r
      (caller_initial_root hc ht hr) (fun b => c.disk.dart (r b)) (fun _ => rfl) y hy'
    rw [htr]
    exact ⟨h1, P, ρ, ⟨l, by rw [hs, callerSteps, htr]; exact h3, h4⟩, h6, fun ev hev => ⟨h2 ev hev, h5⟩⟩

theorem survives_unique {E : FDisk} {b w j P Q} (h : Survives E b w j P) (h' : Survives E b w j Q) : P = Q := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨l', h3, h4⟩ := h'
  rw [P489.run_unique h1 h3] at h2
  exact Option.some.inj (h2.symm.trans h4)

theorem crossed_some {n : ℕ+} {M : ST1.Decorated n} {d : TutteSide M} {u} (h : I01.crossedFlag d = some u) : d = .inl u := by
  cases d with
  | inl t => simpa [I01.crossedFlag] using h
  | inr q => simp [I01.crossedFlag] at h

/-- A crossed side of the panel of a step: the step exposes a face, and the side is a crossed side of its ring. -/
theorem panel_flag {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {u} :
    ∀ i : Fin (facePanel x z e).length, (facePanel x z e).flag i = some u → ∃ s runs, e.step = .face s runs ∧
      ∃ e₀, FacePanelIdentification x z s runs e.child e.after.disk e₀ ∧ ∃ q : Fin (runWord s runs).length,
        (facePanel x z e).baseIndex i = baseNumber s runs q ∧ z.disk.dart (e₀ (.inr (q, (runWord s runs)[q]))) = .inl u := by
  cases hs : e.step with
  | bridge s j =>
    have hF : facePanel x z e = emptyPanel _ := by unfold facePanel; rw [hs]
    rw [hF]; exact fun i => i.elim0
  | face s runs =>
    by_cases hx : ∃ e₀, FacePanelIdentification x z s runs e.child e.after.disk e₀
    · have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length, fun i => baseNumber s runs i,
          fun i => I01.crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i])))),
          fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map (fun b => sideNumber (z.disk.dart (hx.choose b))),
          fun i => (runWord s runs)[i]⟩ := by
        unfold facePanel; rw [hs]; exact dite_eq_left hx
      rw [hF]
      exact fun i hi => ⟨s, runs, rfl, _, hx.choose_spec, i, rfl, crossed_some hi⟩
    · have hF : facePanel x z e = emptyPanel _ := by unfold facePanel; rw [hs]; exact dite_eq_right hx
      rw [hF]; exact fun i => i.elim0

theorem event_face {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} (h : IsPeelEvent x z e) {s runs}
    (hs : e.step = .face s runs) : EmbeddedFace x z s runs e.child e.after.disk := by
  have hm := h.2.2.2.2
  rw [hs] at hm
  cases hi : e.instruction with
  | bridge => rw [hi] at hm; exact hm.elim
  | face => rw [hi] at hm; exact hm.2.2.1

section
variable {c : FanCaller (ST1.representative x.1.1)} {E : FDisk} {r : DiskDart E.1.2 ≃ DiskDart c.disk.filling.2} {l₀ : List (Piece E.1)}

/-- The sides of the explorer after `j` steps. -/
theorem state_darts (hc : CallerValid c) (hr : IsReroot E.1 c.disk.filling c.sourceIndex r)
    (h : Explores E (callerSplit x c) (callerSteps x c) l₀) {j : ℕ} {y} (hy : stateOf x c j = some y) :
    range y.disk.dart ⊆ range c.disk.dart ∧
      ∀ β, c.disk.dart (r β) ∈ range y.disk.dart ↔ β ∈ restDarts E (callerSplit x c) (callerSteps x c) j := by
  obtain ⟨h1, P, ρ, h2, h3, -⟩ := survivor hc hr h hy
  refine ⟨?_, fun β => ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := ρ.surjective a
    exact ⟨_, h3 b⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := ρ.surjective a
    refine ⟨by simpa [callerSteps] using h1, P, h2, b, r.injective (hc.1 ?_)⟩
    rw [h3 b, ha]
  · rintro ⟨-, Q, hQ, b, rfl⟩
    obtain rfl := survives_unique h2 hQ
    exact ⟨ρ b, (h3 b).symm⟩

theorem state_succ {j : ℕ} {e} (he : (callerTrace x c)[j]? = some e) : stateOf x c (j + 1) = some e.after := by
  simp [stateOf, he]
end

/-- **The gap of the callers.** -/
theorem callerDarts : CallerDarts := by
  intro k x c hc E r hr l₀ h τ s B hB
  have hK : c.disk.filling.1 = E.1.1 := hr.1.symm
  rw [hK] at hB
  cases hB with
  | off l m hlm hs =>
    refine ⟨?_, _, .inl (.off l m hlm fun i a hi hm ha => ?_), ?_⟩
    · rintro d ⟨i, z, e, -, -, hz, -, hd, -⟩
      exact (state_darts hc hr h hz).1 hd
    · simp only [callerSteps, List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨e, he, rfl⟩ := ha
      exact hs i e hi hm he
    · rintro β ⟨i, z, e, h1, h2, hz, he, hd, hd'⟩
      refine ⟨i, h1, h2, ?_, ((state_darts hc hr h hz).2 β).1 hd, fun hn => hd' (((state_darts hc hr h (state_succ he)).2 β).2 hn)⟩
      simpa [callerSteps] using (List.getElem?_eq_some_iff.1 he).1
  | rest l hl =>
    refine ⟨?_, _, .inl (.rest l hl), ?_⟩
    · rintro d ⟨z, hz, hd⟩
      exact (state_darts hc hr h hz).1 hd
    · rintro β ⟨z, hz, hd⟩
      exact ((state_darts hc hr h hz).2 β).1 hd
  | ring l lo hi hlh =>
    have key : ∀ d ∈ ringSides x c l lo hi, d ∈ range c.disk.dart ∧
        ∀ β, c.disk.dart (r β) = d → β ∈ ringDarts E (callerSplit x c) (callerSteps x c) l lo hi := by
      rintro d ⟨z, e, hz, he, i, h1, h2, u, hu, rfl⟩
      obtain ⟨-, P, ρ, hP, hd, hev⟩ := survivor hc hr h hz
      obtain ⟨hpe, hroot⟩ := hev e he
      obtain ⟨s', runs, hs, e₀, he₀, q, hq, hqu⟩ := panel_flag i hu
      obtain ⟨hk, hsum, hper, -⟩ := event_face hpe hs
      refine ⟨(state_darts hc hr h hz).1 ⟨_, hqu⟩, fun β hβ => ?_⟩
      refine ⟨P, s', runs, e.child.filling, e.after.disk.filling, e₀.trans ρ.symm, q, hP, by simp [callerSteps, he, hs], hk, hsum.symm,
        by rw [hroot.per]; exact hper, hroot.join hpe.1.1 he₀.1, hq ▸ h1, hq ▸ h2, r.injective (hc.1 ?_)⟩
      rw [hβ, hd]
      simpa using hqu.symm
    refine ⟨fun d hd => (key d hd).1, _, .inr (.ring l lo hi hlh), fun β hβ => (key _ hβ).2 β rfl⟩

#print axioms callerDarts
end CriticalFK.P1172
