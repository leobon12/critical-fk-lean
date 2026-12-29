import CriticalFK.S20StatementsDiscrete
import CriticalFK.P160Slots

/-! Exact occurrence-list persistence and transfer, including degenerate moves. -/
namespace CriticalFK.P392
open F14 S08 S20

theorem replace_side (b : SlotFrame) (s : Side) (xs : List ℕ) (a : ℕ) :
    (b.replace s xs a).sideList s = xs := by cases s <;> rfl

theorem replace_other (b : SlotFrame) (s : Side) (xs : List ℕ) (a : ℕ) :
    (b.replace s xs a).sideList s.other = b.sideList s.other := by cases s <;> rfl

theorem bridge_output {b c : SlotFrame} {s : Side} {j paired : ℕ}
    (h : bridgeSlots b s j paired = some c) :
    c.sideList s = (b.sideList s).take ((b.sideList s).length - j - 2) ∧
    c.sideList s.other = b.sideList s.other := by
  rw [P160.bridge_eq] at h
  split_ifs at h with ht hj
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨d, _, a, _, h⟩ := h
  split_ifs at h with hd
  cases h
  exact ⟨replace_side .., replace_other ..⟩

theorem face_output {b c : SlotFrame} {s : Side} {k : ℕ} {xs : List ℕ}
    {coincide : Bool} (hk : k ≠ 1) (h : faceSlots b s k xs coincide = some c) :
    c.sideList s = b.sideList s ++ xs.dropLast ∧
    c.sideList s.other = b.sideList s.other ∧ xs.getLast? = some c.active := by
  rw [P160.face_eq] at h
  simp only [hk, ite_false] at h
  split_ifs at h with ht hx
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  cases h
  refine ⟨replace_side .., replace_other .., ?_⟩
  cases s <;> exact ha

theorem monogon_output {b c : SlotFrame} {s : Side} {xs : List ℕ}
    {coincide : Bool} (h : faceSlots b s 1 xs coincide = some c) :
    c.sideList s = (b.sideList s).dropLast ∧
    c.sideList s.other = b.sideList s.other := by
  rw [P160.face_eq] at h
  simp only at h
  split_ifs at h with ht hx
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨a, _, h⟩ := h
  split_ifs at h with ha
  cases h
  exact ⟨replace_side .., replace_other ..⟩

theorem clear_step {b c : SlotFrame} {a : SlotInstruction} {side : Side}
    {I : List ℕ} (h : ClearOf b a side I) (hc : applySlot b a = some c) :
    I.Sublist (c.sideList side) := by
  have other_eq {s : Side} (hs : s ≠ side) : side = s.other := by
    cases s <;> cases side <;> simp_all [Side.other]
  cases a with
  | bridge s j paired =>
    obtain ⟨hchosen, hother⟩ := bridge_output hc
    by_cases hs : s = side
    · subst side
      rw [hchosen]
      exact h.2 rfl
    · rw [other_eq hs, hother]
      simpa only [← other_eq hs] using h.1
  | face s k xs coincide =>
    by_cases hk : k = 1
    · subst k
      obtain ⟨hchosen, hother⟩ := monogon_output hc
      by_cases hs : s = side
      · subst side
        rw [hchosen]
        exact h.2 rfl rfl
      · rw [other_eq hs, hother]
        simpa only [← other_eq hs] using h.1
    · obtain ⟨hchosen, hother, _⟩ := face_output hk hc
      by_cases hs : s = side
      · subst side
        rw [hchosen]
        exact h.1.trans (List.sublist_append_left ..)
      · rw [other_eq hs, hother]
        simpa only [← other_eq hs] using h.1

theorem L10_11_persistence_of : S20.L10_11_persistence := by
  intro b w side I
  induction w generalizing b with
  | nil =>
    intro h c hc
    simp only [exploreSlots, List.mem_singleton] at hc
    exact hc ▸ h
  | cons a w ih =>
    rintro ⟨h, c, hc, hw⟩ d hd
    simp only [exploreSlots, hc, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact h.1
    · exact ih c hw d hd

theorem L10_11_transfer_of : S20.L10_11_transfer := by
  refine ⟨?_, ?_, ?_⟩
  · intro b s k xs coincide c hk hc
    exact face_output (by omega) hc
  · intro b s j paired c hc
    exact bridge_output hc
  · intro b s h k hh hk
    unfold detachedHeight
    omega

theorem L10_11_of : S20.L10_11 :=
  ⟨L10_11_persistence_of, L10_11_transfer_of⟩

end CriticalFK.P392
