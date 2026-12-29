import CriticalFK.P933Cut
import CriticalFK.P933Plan
import CriticalFK.P474RandomFork
import CriticalFK.P474RandomRegularity
import CriticalFK.P228Geometry
import CriticalFK.P114Shift

/-! Data separating the boundary-contact and capacity-continuation arguments. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P980
open S07 P933

/-- The raw and pinched versions of the child at a strict crossing. -/
structure CrossingChild (c : ℝ) (a : S07.Side) (u : ℝ)
    (w : P474.FieldInput) (t : ℝ≥0) where
  index : ℕ
  raw : S05.PinchDisk S05.D
  ch : S05.PinchDisk S05.D
  raw_eq : S05.rawCut 2 w.1 (inputGeometry c w) index = some raw
  pinched : ch = S05.pinchChild 2 w.1 (inputGeometry c w) raw
  selected : jumpComponent (S44.branchInField w.1 c w.2) t a = some ch
  negative : ch.positive = false
  time_eq : ch.time = t
  side_eq : ch.side = toBool a
  perimeter : ch.perimeter = sideLeft (P474.inputPath c w) a t -
    sidePath (P474.inputPath c w) a t

theorem crossingChild_exists {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0}
    (hm : MatchedJumps (S44.branchInField w.1 c w.2))
    (hc : Crossing (P474.inputPath c w) a u t) :
    Nonempty (CrossingChild c a u w t) := by
  obtain ⟨n, raw, ch, hr, hp, hs, hn, ht, ha, hl⟩ := crossing_record hm hc
  exact ⟨⟨n, raw, ch, hr, hp, hs, hn, ht, ha, hl⟩⟩

/-- Only capacity-time information; no quantum-clock or length splice. -/
structure Continuation (z : S05.Split) (c : ℝ) (a : S07.Side) (u : ℝ)
    (w : P474.FieldInput) (t : ℝ≥0) (raw ch : S05.PinchDisk S05.D) where
  start : ℝ≥0
  rate : ℝ≥0
  rate_pos : 0 < rate
  before : S44.SameUntil w.1.1.2 w.1.2 (redirectDisk z a u w).2
    (inputGeometry c w) (redirectGeometry z c a u w) raw.time start
  trace : ∀ s, S05.parentTrace (redirectDisk z a u w)
      (redirectGeometry z c a u w) (start + s) =
    ch.chart (S05.parentTrace (childDisk c a u w t ch)
      (childGeometry c a u w t ch) (rate * s))
  tours : ∀ s, S44.InTour (redirectGeometry z c a u w) (start + s) ↔
    S44.InTour (childGeometry c a u w t ch) (rate * s)

/-- Input-space hypotheses for applying the geometric fork. -/
structure ForkSetup (z : S05.Split) (c : ℝ) (a : S07.Side) (u : ℝ)
    (w : P474.FieldInput) : Prop where
  marks : P112.Marks w.1
  fair : P100.Fair (inputGeometry c w)
  redirect_marks : P112.Marks (redirectDisk z a u w)
  redirect_fair : P100.Fair (redirectGeometry z c a u w)
  matched : MatchedJumps (S44.branchInField w.1 c w.2)
  fork : P474.ForkAtMarks c (w.1.1.2, w.1.2, (redirectDisk z a u w).2) w.2

theorem forkData_of_continuation {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (R : CrossingChild c a u w t)
    (hl : R.ch.chart (childDisk c a u w t R.ch).2 = (redirectDisk z a u w).2)
    (C : Continuation z c a u w t R.raw R.ch) : Nonempty (ForkData z c a u w t) := by
  exact ⟨⟨R.index, R.raw, R.ch, C.start, C.rate, C.rate_pos, R.raw_eq,
    R.pinched, R.selected, R.negative, R.time_eq, R.side_eq, C.before, hl,
    C.trace, C.tours⟩⟩

end CriticalFK.P980
