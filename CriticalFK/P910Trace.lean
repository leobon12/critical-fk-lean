import CriticalFK.P656Callers
import CriticalFK.P656Frame

/-! P910: perimeters of the detached disks and of the last survivor are functions of split and word. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P910
open I01 S03 S08 P656

variable {k : ℕ} {x : FiniteSample k}

theorem event_child {z : PeelState (ST1.representative x.1.1)} {a} (h : IsPeelEvent x z a) : a.step.child = a.child.filling.1 := by
  obtain ⟨_, _, _, _, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · exact h.2.2.1
  · exact h.2.2.1.2.1

theorem trace_perimeters (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) :
    childPerimeters z.frame.lengths ((peelTrace x fuel z).map (·.step)) =
      (peelTrace x fuel z).map (·.child.filling.1) ++ [(finalState x fuel z).frame.lengths.perimeter] ∧
    runLengths z.frame.lengths ((peelTrace x fuel z).map (·.step)) = some (finalState x fuel z).frame.lengths := by
  induction fuel generalizing z with
  | zero => simp [peelTrace, finalState, childPerimeters, runLengths]
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn, finalState, childPerimeters, runLengths]
    | some a =>
      have ha := nextPeel_some hn
      obtain ⟨h1, h2⟩ := ih a.after
      rw [finalState_succ x fuel z hn]
      have ht : peelTrace x (fuel + 1) z = a :: peelTrace x fuel a.after := by simp only [peelTrace, hn]
      rw [ht]
      simp only [List.map_cons, childPerimeters, runLengths, ha.2.2.2.1, Option.bind_some, h1, h2, event_child ha, List.cons_append,
        and_self]

/-- The perimeters of the detached disks of a caller. -/
theorem caller_perimeters (c : FanCaller (ST1.representative x.1.1)) (ht : (c.target x).isSome) :
    ∃ r, childPerimeters (S48.callerSplit x c) (S48.callerSteps x c) = (callerTrace x c).map (·.child.filling.1) ++ [r] := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  have h := (trace_perimeters (x := x) (6 * (k + 1) + 1)
    ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩).1
  unfold S48.callerSplit S48.callerSteps callerTrace
  rw [ht]
  exact ⟨_, h⟩

theorem steps_length (c : FanCaller (ST1.representative x.1.1)) : (S48.callerSteps x c).length = (callerTrace x c).length := by
  simp [S48.callerSteps]

theorem trace_nil {c : FanCaller (ST1.representative x.1.1)} (ht : c.target x = none) : callerTrace x c = [] := by
  simp [callerTrace, ht]

/-- Two callers with the same split and word have detached disks with the same perimeters. -/
theorem perimeters_congr {k' : ℕ} {x' : FiniteSample k'} {c : FanCaller (ST1.representative x.1.1)}
    {c' : FanCaller (ST1.representative x'.1.1)} (h1 : S48.callerSplit x c = S48.callerSplit x' c')
    (h2 : S48.callerSteps x c = S48.callerSteps x' c') :
    (callerTrace x c).map (·.child.filling.1) = (callerTrace x' c').map (·.child.filling.1) := by
  have hl : (callerTrace x c).length = (callerTrace x' c').length := by rw [← steps_length, ← steps_length, h2]
  by_cases h3 : (c.target x).isSome
  · by_cases h4 : (c'.target x').isSome
    · obtain ⟨r, hr⟩ := caller_perimeters c h3
      obtain ⟨r', hr'⟩ := caller_perimeters c' h4
      rw [h1, h2, hr'] at hr
      exact (List.append_inj hr (by simp [hl])).1.symm
    · rw [trace_nil (Option.not_isSome_iff_eq_none.1 h4)] at hl ⊢
      rw [List.eq_nil_of_length_eq_zero hl]; rfl
  · rw [trace_nil (Option.not_isSome_iff_eq_none.1 h3)] at hl ⊢
    rw [List.eq_nil_of_length_eq_zero hl.symm]; rfl

/-- If anything is peeled, the terminal caller has the perimeter of the last survivor. -/
theorem terminal_perimeter {c d : FanCaller (ST1.representative x.1.1)} (hd : terminalCaller x c = some d) (hne : callerTrace x c ≠ []) :
    ((runLengths (S48.callerSplit x c) (S48.callerSteps x c)).map (·.perimeter)).getD 0 = d.disk.filling.1 := by
  unfold terminalCaller at hd
  cases ht : c.target x with
  | none => simp [ht] at hd
  | some t =>
    let z : PeelState (ST1.representative x.1.1) := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    have hr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z := by unfold callerTrace; rw [ht]; rfl
    cases hl : (callerTrace x c).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hne
    | some a =>
      simp only [ht, bind, Option.bind, hl, Option.map_some, Option.getD_some] at hd
      split_ifs at hd with he
      cases hd
      obtain ⟨y, hy⟩ := trace_event _ _ (hr ▸ last_event hl)
      have h1 := (trace_perimeters (6 * (k + 1) + 1) z).2
      have h2 : finalState x (6 * (k + 1) + 1) z = a.after := by unfold finalState; rw [← hr, hl]; rfl
      have h3 : S48.callerSplit x c = z.frame.lengths := by unfold S48.callerSplit; rw [ht]; rfl
      rw [h3, S48.callerSteps, hr, h1, h2]
      exact (valid_perimeter hy.2.1).symm

end CriticalFK.P910
