import CriticalFK.P1172Caller
import CriticalFK.P1491Labels
import CriticalFK.P488Paths

/-! P2010, finite side: the side with the number of an occurrence of the frame of a caller is the dart of this occurrence in the source-rooted disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2010
open S48 I01 S03 S08 P656 P660

variable {k : ℕ} {x : FiniteSample k}

/-- States of the trace are valid, with the lengths of the word. -/
theorem state_read (j : ℕ) : ∀ (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)), z.Valid →
    ∀ y, (if j = 0 then some z else ((peelTrace x fuel z)[j - 1]?).map (·.after)) = some y →
      y.Valid ∧ runLengths z.frame.lengths (((peelTrace x fuel z).map (·.step)).take j) = some y.frame.lengths := by
  induction j with
  | zero =>
    intro fuel z hz y hy
    obtain rfl : z = y := by simpa using hy
    exact ⟨hz, by simp [runLengths]⟩
  | succ j ih =>
    intro fuel z hz y hy
    cases fuel with
    | zero => simp [peelTrace] at hy
    | succ fuel =>
      cases hn : nextPeel x z with
      | none => simp [peelTrace, hn] at hy
      | some a =>
        have ha := nextPeel_some hn
        have hy' : (if j = 0 then some a.after else ((peelTrace x fuel a.after)[j - 1]?).map (·.after)) = some y := by
          cases j with
          | zero => simpa [peelTrace, hn] using hy
          | succ j => simpa [peelTrace, hn] using hy
        obtain ⟨h1, h2⟩ := ih fuel a.after ha.2.1 y hy'
        refine ⟨h1, ?_⟩
        simp only [peelTrace, hn, List.map_cons, List.take_succ_cons, runLengths, ha.2.2.2.1, Option.bind_some]
        exact h2

/-- The entry of the rim of a frame at an occurrence. -/
theorem rim_occ (f : SlotFrame) {o : F14.Occurrence} (ho : o.Valid f.lengths.left f.lengths.right) :
    (frameRim f)[occSlot f.lengths o]? = some (P1491.occNumber f o) ∧ occSlot f.lengths o < f.lengths.perimeter := by
  obtain ⟨s, h⟩ := o
  obtain ⟨t, c, l, r⟩ := f
  cases s
  · have ho : h ≤ l.length := ho
    simp only [occSlot, P1491.occNumber, frameRim, SlotFrame.lengths, SideLengths.perimeter]
    refine ⟨?_, by omega⟩
    rw [show l.length + 1 - h = (l.length - h) + 1 by omega, List.getElem?_cons_succ]
    rcases h with _ | h
    · simp
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega), List.getElem?_cons_succ,
        show l.length - 1 - (l.length - (h + 1)) = h by omega, List.getElem?_eq_getElem (by omega)]
      simp
  · have ho : h ≤ r.length := ho
    simp only [occSlot, P1491.occNumber, frameRim, SlotFrame.lengths, SideLengths.perimeter]
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    rcases ho.eq_or_lt with rfl | hlt
    · rw [show l.length + 2 + r.length = l.length + r.length + 2 by omega, Nat.mod_self]
      simp
    · rw [Nat.mod_eq_of_lt (by omega), show l.length + 2 + h = (l.length + 1 + h) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp; omega), List.length_reverse, show l.length + 1 + h - l.length = h + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      simp

/-- **The dart of an occurrence of a caller.** -/
theorem state_occ {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {E : FDisk} {r : DiskDart E.1.2 ≃ DiskDart c.disk.filling.2}
    (hr : IsReroot E.1 c.disk.filling c.sourceIndex r) (hne : callerSteps x c ≠ []) {i : ℕ} {y}
    (hy : stateOf x c i = some y) {o : F14.Occurrence} (ho : o.Valid y.frame.lengths.left y.frame.lengths.right) :
    beforeLengths (callerSplit x c) (asSequence (callerSteps x c)) i = some y.frame.lengths ∧
      ∃ d, OccAt E (callerSplit x c) (callerSteps x c) i o d ∧ ∀ s, sideNumber s = P1491.occNumber y.frame o → s = c.disk.dart (r d) := by
  cases ht : c.target x with
  | none => exact absurd (by simp [callerSteps, callerTrace, ht]) hne
  | some t =>
    let z : PeelState (ST1.representative x.1.1) := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z := by simp only [callerTrace, ht, routeTrace, z]
    have hs : callerSplit x c = z.frame.lengths := by simp only [callerSplit, ht, Option.getD_some, z]
    have hy' : (if i = 0 then some z else ((peelTrace x (6 * (k + 1) + 1) z)[i - 1]?).map (·.after)) = some y := by
      rw [← htr, ← hy]; simp only [stateOf, ht, Option.getD_some, z]
    obtain ⟨h1, -, l, P, ρ, h3, h4, h5, h6⟩ := P1172.survivor_run (x := x) i (6 * (k + 1) + 1) z (caller_initial hc ht) E.1 (wholePiece E.1) r
      (caller_initial_root hc ht hr) (fun b => c.disk.dart (r b)) (fun _ => rfl) y hy'
    obtain ⟨k1, k2⟩ := state_read (x := x) i (6 * (k + 1) + 1) z (caller_initial hc ht) y hy'
    have hb : beforeLengths (callerSplit x c) (asSequence (callerSteps x c)) i = some y.frame.lengths := by
      rw [P488.before_word _ _ (by simpa [callerSteps, htr] using h1), hs, callerSteps, htr]; exact k2
    refine ⟨hb, ?_⟩
    obtain ⟨g1, g2⟩ := rim_occ y.frame ho
    have hper : P.filling.1 = y.frame.lengths.perimeter := h5.per.trans (valid_perimeter k1)
    obtain ⟨a, ha⟩ := P487.bd_exists P.filling.2 (by omega) (occSlot y.frame.lengths o)
    refine ⟨P.dart a, ⟨_, l, P, hb, ho, by rw [hs, callerSteps, htr]; exact h3, h4, by rw [ha]; rfl⟩, fun s hs' => ?_⟩
    have h7 := boundary_get_eq (atRoot y.disk P.filling ρ) (show occSlot y.frame.lengths o < P.filling.1 by omega) ha
    rw [h5.rim k1, g1] at h7
    refine sideNumber_injective (hs'.trans ((Option.some.inj h7).trans ?_))
    exact congrArg sideNumber (h6 a).symm

end CriticalFK.P2010
