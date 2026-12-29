import CriticalFK.P933Core

/-! Capacity-time data at the particular strict crossing. These are ordinary
geometric and clock premises, not quantum length-path splice assertions. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P933
open S07

theorem sideLabel_mem {z : S05.Split} (hz : z ∈ F04.positiveQuadrant)
    {a : S07.Side} {u : ℝ} (hu : 0 < u) (huz : u < coordinate a z) :
    S44.sideLabel z a u ∈ Ioo (0 : ℝ) 1 := by
  change 0 < z.1 ∧ 0 < z.2 at hz
  have hd : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  cases a <;> simp only [coordinate] at huz <;>
    simp only [S44.sideLabel, mem_Ioo] <;> constructor
  · exact div_pos (sub_pos.2 huz) hd
  · exact (div_lt_one hd).2 (by linarith [hz.2])
  · exact div_pos (add_pos hz.1 hu) hd
  · exact (div_lt_one hd).2 (by linarith)

theorem crossing_negative {v : CornerPath} {a : S07.Side} {u : ℝ} {t : ℝ≥0}
    (H : Crossing v a u t) : sideJump v a t < 0 :=
  sub_neg.2 (H.2.1.trans H.2.2.1)

def inputGeometry (c : ℝ) (w : P474.FieldInput) : S05.Geometry :=
  S44.geo c w.1.1.2 w.1.2 w.2

def redirectDisk (z : S05.Split) (a : S07.Side) (u : ℝ)
    (w : P474.FieldInput) : S05.MarkedD :=
  freshMarked w.1.1 (S44.sideLabel z a u)

def redirectGeometry (z : S05.Split) (c : ℝ) (a : S07.Side) (u : ℝ)
    (w : P474.FieldInput) : S05.Geometry :=
  S44.geo c (redirectDisk z a u w).1.2 (redirectDisk z a u w).2 w.2

def childDisk (c : ℝ) (a : S07.Side) (u : ℝ) (w : P474.FieldInput)
    (t : ℝ≥0) (ch : S05.PinchDisk S05.D) : S05.MarkedD :=
  freshMarked ch.disk (S44.cutLabel a (sideLeft (P474.inputPath c w) a t)
    (sidePath (P474.inputPath c w) a t) u)

def childField (w : P474.FieldInput) (ch : S05.PinchDisk S05.D) : Fld dWin :=
  pullAdd dWin ch.chart (fun _ => 0) w.2

def childGeometry (c : ℝ) (a : S07.Side) (u : ℝ) (w : P474.FieldInput)
    (t : ℝ≥0) (ch : S05.PinchDisk S05.D) : S05.Geometry :=
  S44.geo c (childDisk c a u w t ch).1.2 (childDisk c a u w t ch).2
    (childField w ch)

/-- The actual negative child, its correct target label, and the capacity-time
continuation. No identity of quantum lengths or quantum durations is a field. -/
structure ForkData (z : S05.Split) (c : ℝ) (a : S07.Side) (u : ℝ)
    (w : P474.FieldInput) (t : ℝ≥0) where
  index : ℕ
  raw : S05.PinchDisk S05.D
  ch : S05.PinchDisk S05.D
  start : ℝ≥0
  rate : ℝ≥0
  rate_pos : 0 < rate
  raw_eq : S05.rawCut 2 w.1 (inputGeometry c w) index = some raw
  pinched : ch = S05.pinchChild 2 w.1 (inputGeometry c w) raw
  selected : jumpComponent (S44.branchInField w.1 c w.2) t a = some ch
  negative : ch.positive = false
  time_eq : ch.time = t
  side_eq : ch.side = toBool a
  before : S44.SameUntil w.1.1.2 w.1.2 (redirectDisk z a u w).2
    (inputGeometry c w) (redirectGeometry z c a u w) raw.time start
  label : ch.chart (childDisk c a u w t ch).2 = (redirectDisk z a u w).2
  trace : ∀ s, S05.parentTrace (redirectDisk z a u w)
      (redirectGeometry z c a u w) (start + s) =
    ch.chart (S05.parentTrace (childDisk c a u w t ch)
      (childGeometry c a u w t ch) (rate * s))
  tours : ∀ s, S44.InTour (redirectGeometry z c a u w) (start + s) ↔
    S44.InTour (childGeometry c a u w t ch) (rate * s)

theorem selectedChild_eq {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t) :
    selectedChild c a u w t = branchPath
      (S44.branchInField (childDisk c a u w t D.ch) c (childField w D.ch)) := by
  simp only [selectedChild, S44.childPaths, D.selected, S44.childLaunch,
    S44.inheritedConstant, D.negative, Bool.false_eq_true, ↓reduceIte,
    S44.initialLaunch, childDisk, childField]

/-- Additivity before and after the capacity cut, including nonnegativity
needed when turning a real-valued count limit into an extended duration. -/
structure ForkClocks {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t) : Prop where
  nonneg : ∀ s, 0 ≤ S05.quantumClock 2 (childDisk c a u w t D.ch)
    (childGeometry c a u w t D.ch) s
  before : ∀ s ≤ D.start,
    S05.quantumClock 2 (redirectDisk z a u w) (redirectGeometry z c a u w) s ≤ t
  tail : ∀ s,
    S05.quantumClock 2 (redirectDisk z a u w) (redirectGeometry z c a u w)
      (D.start + s) = (t : ℝ) +
    S05.quantumClock 2 (childDisk c a u w t D.ch)
      (childGeometry c a u w t D.ch) (D.rate * s)

end CriticalFK.P933
