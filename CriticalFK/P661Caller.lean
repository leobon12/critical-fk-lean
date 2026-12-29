import CriticalFK.P661J1
import CriticalFK.P661Root
import CriticalFK.P656Trace
import CriticalFK.P656Boundary

/-! P661: the readouts of one finite caller in terms of its split and its word. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

/-- Side lengths after `i` steps, constant after the end. -/
def callerSides {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (i : ℕ) : SideLengths :=
  let ls := callerSplit x c :: (callerTrace x c).map (·.after.frame.lengths)
  (ls[min i (ls.length - 1)]?).getD (callerSplit x c)

theorem callerPath_eq {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (P : ℝ) :
    callerPath x c P = sidesPath P (callerSides x c) := rfl

theorem trace_lengths {k : ℕ} (x : FiniteSample k) : ∀ (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) (i : ℕ),
    runLengths z.frame.lengths (((peelTrace x fuel z).map (·.step)).take i) =
      some (((z.frame.lengths :: (peelTrace x fuel z).map (·.after.frame.lengths))[min i (peelTrace x fuel z).length]?).getD
        z.frame.lengths)
  | 0, z, i => by simp [peelTrace, runLengths]
  | fuel + 1, z, i => by
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn, runLengths]
    | some a =>
      cases i with
      | zero => simp [runLengths]
      | succ i =>
        have h1 := (P656.nextPeel_some hn).2.2.2.1
        have h2 := trace_lengths x fuel a.after i
        simp only [peelTrace, hn, List.map_cons, List.take_succ_cons, runLengths, h1, Option.bind_some, h2, List.length_cons,
          Nat.add_min_add_right, List.getElem?_cons_succ]
        have h3 : min i (peelTrace x fuel a.after).length <
            (a.after.frame.lengths :: (peelTrace x fuel a.after).map (·.after.frame.lengths)).length := by
          simp only [List.length_cons, List.length_map]; omega
        rw [List.getElem?_eq_getElem h3]
        rfl

theorem callerSides_run {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (i : ℕ) :
    runLengths (callerSplit x c) ((callerSteps x c).take i) = some (callerSides x c i) := by
  have key : ∃ (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)), z.frame.lengths = callerSplit x c ∧
      callerTrace x c = peelTrace x fuel z := by
    cases ht : c.target x with
    | none =>
      exact ⟨0, ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x).getD c.active))⟩, rfl,
        by simp [callerTrace, ht, peelTrace]⟩
    | some t =>
      exact ⟨6 * (k + 1) + 1, ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩,
        by simp [callerSplit, ht], by simp [callerTrace, ht, routeTrace]⟩
  obtain ⟨fuel, z, h1, h2⟩ := key
  have h := trace_lengths x fuel z i
  unfold callerSteps callerSides
  simp only [h2, ← h1, List.length_cons, List.length_map, Nat.add_sub_cancel]
  exact h

instance {n : ℕ+} (M : ST1.Decorated n) : Nonempty (FanCaller M) :=
  ⟨⟨⟨⟨0, S03.pointDisk⟩, fun a => Fin.elim0 a, (ST1.root n, false), true⟩, [], [], [], 0, false, false⟩⟩

theorem idx_out {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {t : ℕ} (h : t ∉ D.boundary) :
    D.boundary.idxOf t = D.filling.1 := by
  rw [List.idxOf_eq_length h, P656.boundary_length]

theorem idx_in {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {t : ℕ} (h : t ∈ D.boundary) :
    D.boundary.idxOf t < D.filling.1 := by
  rw [← P656.boundary_length]; exact List.idxOf_lt_length_iff.2 h

end CriticalFK.P661
