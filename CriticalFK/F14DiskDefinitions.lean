import CriticalFK.F14Definitions
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace CriticalFK.F14
open scoped ENNReal

/-- Recursive codes for (3.3), with a fair direction recorded at every ring.
Each signed ring has weight X^(k+l): summing its two directions restores
the loop factor 2. This is an explicit combinatorial model; identification
with the paper's embedded maps is an additional bijection, not a field here. -/
inductive DiskCode where
  | point
  | bridge (left right : DiskCode)
  | ring (perimeter : ℕ) (side : Side) (runs : List ℕ) (inner outer : DiskCode)
  deriving DecidableEq

def DiskCode.perimeter : DiskCode → ℕ
  | .point => 0
  | .bridge a b => a.perimeter + b.perimeter + 2
  | .ring p _ _ _ _ => p

def DiskCode.WellFormed : DiskCode → Prop
  | .point => True
  | .bridge a b => a.WellFormed ∧ b.WellFormed
  | .ring p _ runs inner outer => 0 < p ∧ 0 < runs.length ∧
      inner.perimeter = runs.sum ∧ outer.perimeter + 2 = p + runs.length ∧
      inner.WellFormed ∧ outer.WellFormed

noncomputable instance (d : DiskCode) : Decidable d.WellFormed := by
  induction d with
  | point => exact isTrue trivial
  | bridge a b ia ib => unfold DiskCode.WellFormed; infer_instance
  | ring p side runs inner outer ii io => unfold DiskCode.WellFormed; infer_instance

def DiskCode.volume : DiskCode → ℕ
  | .point => 0
  | .bridge a b => a.volume + b.volume
  | .ring _ _ runs inner outer => runs.length + runs.sum + inner.volume + outer.volume

def DiskCode.localVolume : DiskCode → ℕ
  | .point | .bridge _ _ => 0
  | .ring _ _ runs _ _ => runs.length + runs.sum

def DiskCode.step : DiskCode → Step
  | .point => .face .left []
  | .bridge a b => if a.perimeter ≤ b.perimeter then
      .bridge .left a.perimeter else .bridge .right b.perimeter
  | .ring _ side runs _ _ => .face side runs

def DiskCode.retained : DiskCode → DiskCode
  | .point => .point
  | .bridge a b => if a.perimeter ≤ b.perimeter then b else a
  | .ring _ _ _ _ outer => outer

def DiskCode.detached : DiskCode → DiskCode
  | .point => .point
  | .bridge a b => if a.perimeter ≤ b.perimeter then a else b
  | .ring _ _ _ inner _ => inner

structure SegmentOutput where
  word : Word
  fillings : List DiskCode
  exposed : ℕ

def SegmentOutput.prepend (d : DiskCode) (r : SegmentOutput) : SegmentOutput :=
  ⟨d.step :: r.word, d.detached :: r.fillings, d.localVolume + r.exposed⟩

/-- Execute the budget and band stopping rule. An absorbed singleton also
stops, and its zero volume is still included in `fillings`. -/
def runSegment (p : ℕ) : ℕ → DiskCode → SegmentOutput
  | 0, d => ⟨[], [d], 0⟩
  | t + 1, d => if InBand p d.perimeter ∧ d ≠ .point then
      (runSegment p t d.retained).prepend d else ⟨[], [d], 0⟩

noncomputable def criticalX : ℝ := 1 / Real.sqrt 32
noncomputable def criticalC : ℝ := 1 / (2 * criticalX)

/-- Nonnegative weight, before perimeter restriction and normalization. -/
noncomputable def diskWeight (d : DiskCode) : ℝ≥0∞ :=
  if d.WellFormed then ENNReal.ofReal criticalX ^ d.volume else 0

noncomputable def partition (p : ℕ) : ℝ≥0∞ :=
  ∑' d : DiskCode, if d.perimeter = p then diskWeight d else 0

noncomputable def diskMass (p : ℕ) (d : DiskCode) : ℝ≥0∞ :=
  (if d.perimeter = p then diskWeight d else 0) / partition p

noncomputable def diskMeanVolume (p : ℕ) : ℝ≥0∞ :=
  ∑' d : DiskCode, diskMass p d * d.volume

noncomputable def criticalF (p : ℕ) : ℝ := criticalC⁻¹ ^ p * (partition p).toReal

noncomputable def segmentWordMass (p : ℕ) (w : Word) : ℝ≥0∞ :=
  ∑' d : DiskCode, if (runSegment p (segmentBudget p) d).word = w
    then diskMass p d else 0

noncomputable def segmentJointMass (p : ℕ) (w : Word) (ds : List DiskCode) : ℝ≥0∞ :=
  ∑' d : DiskCode, if (runSegment p (segmentBudget p) d).word = w ∧
      (runSegment p (segmentBudget p) d).fillings = ds then diskMass p d else 0

noncomputable def fillingProduct : List ℕ → List DiskCode → ℝ≥0∞
  | [], [] => 1
  | q :: qs, d :: ds => diskMass q d * fillingProduct qs ds
  | _, _ => 0

def DiskCode.nodes : DiskCode → ℕ
  | .point => 0
  | .bridge a b => a.nodes + b.nodes + 1
  | .ring _ _ _ a b => a.nodes + b.nodes + 1

noncomputable def childCount (p q : ℕ) (d : DiskCode) : ℕ :=
  ((runSegment p (segmentBudget p) d).fillings.filter (fun e => e.perimeter = q)).length

noncomputable def expectedChildCount (p q : ℕ) : ℝ≥0∞ :=
  ∑' d : DiskCode, diskMass p d * childCount p q d

noncomputable def spineKernel (p q : ℕ) : ℝ≥0∞ :=
  if 0 < p ∧ 0 < q then
    diskMeanVolume q / diskMeanVolume p * expectedChildCount p q else 0

/-- Full marked raw alphabet: the factor 2^(-k-l) is per run vector.
Unlike `rawIncrementWeight`, this weight can be summed over ring marks. -/
noncomputable def markedRawWeight : Step → ℝ
  | .bridge _ j => criticalC⁻¹ ^ 2 * criticalF j
  | .face _ runs => if 0 < runs.length then
      criticalC⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (runs.length + runs.sum) * criticalF runs.sum
      else 0

end CriticalFK.F14
