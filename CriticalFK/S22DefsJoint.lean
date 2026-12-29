import CriticalFK.ST4Finite
import CriticalFK.S22DefsCalibration
import CriticalFK.ST1RandomModel
import CriticalFK.ST2Law
import CriticalFK.ST3Joint
import CriticalFK.S03DefsUnits

/-! Carrier adapters and calibration observables. ST1 and ST3 currently expose
different loop/compact carriers. These maps reuse the same parametrized loops
and ordered vertex pairs. They define no new sphere, metric or loop quotient.
All probability/measurability claims about these maps are separate statements. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology Classical
namespace CriticalFK.S22
open ST1 ST1.FiniteModel

/-- Fixed finite enumeration resolves flag-boundary ties; fallback is the root
flag. Almost sure coverage and the zero-area tie set are separate obligations. -/
def containingFlag {n : ℕ+} (M : PlanarMap n) (x : FlagSphere M.val) : Flag n :=
  ((Finset.univ : Finset (Flag n)).toList.find?
    (fun t => decide (x ∈ Set.range (flagInclusion M.val t)))).getD (root n, false)

def sampledVertex {n : ℕ+} (s : Sample n) (i : Fin 3) : Vertex (representative s.1).1.val :=
  let M := (representative s.1).1
  (vertexGraph M.val).connectedComponentMk (containingFlag M (s.2.val i)).1

/-- The integer distance uses ALL original primal edges. -/
def sampledDistance {n : ℕ+} (s : Sample n) : ℝ :=
  graphDistance (representative s.1).1.val (sampledVertex s 0) (sampledVertex s 1)

def sampledDistanceLaw (n : ℕ+) : Measure ℝ := (sampleMeasure n).map sampledDistance

/-- Each positive-diameter occurrence is mapped individually; multiplicities
are retained. The guard makes the adapter total before carrier equivalence. -/
def convertLoop (l : ST1.NonconstantLoop) : Option ST3.NonconstantLoop :=
  let l' := ST3.loopOf (Quot.out l.val)
  if h : 0 < l'.diameter then some ⟨l', h⟩ else none

def finiteLoopsInTarget {n : ℕ+} (s : Sample n) : ST3.LoopCollection :=
  ST4.loopCollection (representative s.1).1 (representative s.1).2 s.2

/-- Same ordered pairs as ST4.distanceGraph, in ST3's sum-metric carrier. -/
def finiteGraphInTarget {n : ℕ+} (s : Sample n) (a : ℝ≥0) : ST3.DistanceGraph :=
  let M := (representative s.1).1
  let f := fun uv : Vertex M.val × Vertex M.val =>
    ({ first := ST4.uniformization M s.2 (vertexPoint M.val uv.1)
       second := ST4.uniformization M s.2 (vertexPoint M.val uv.2)
       height := a * (graphDistance M.val uv.1 uv.2 : ℝ≥0) } : ST3.GraphPoint)
  { carrier := Set.range f
    isCompact' := (Set.finite_range f).isCompact
    nonempty' := ⟨f ((vertexGraph M.val).connectedComponentMk (root n),
      (vertexGraph M.val).connectedComponentMk (root n)), _, rfl⟩ }

def finiteObservation {n : ℕ+} (a : ℝ≥0) (s : Sample n) : ST3.JointWithMesh :=
  (ST3.jointState (ST4.embeddedArea (representative s.1).1 s.2) (finiteGraphInTarget s a)
    (finiteLoopsInTarget s), ST4.flagMesh (representative s.1).1 s.2)

def finiteJointMeasure (n : ℕ+) (a : ℝ≥0) : Measure ST3.JointWithMesh :=
  (sampleMeasure n).map (finiteObservation a)

/-- NNReal carrier conversion, total even on the exceptional field set. -/
def targetMetric (D : ST2.DGMetric) (c : ℝ≥0) (h : ST2.HMinusOne) :
    C(ST3.Sphere × ST3.Sphere, ℝ≥0) :=
  ⟨fun p => (c : ℝ).toNNReal * (ST2.criticalMetric D h p).toNNReal, by fun_prop⟩

def targetObservation (D : ST2.DGMetric) (c : ℝ≥0)
    (x : ST2.State × ST3.LoopCollection) : ST3.JointWithMesh :=
  (ST3.jointState x.1.2 (ST3.metricGraph (targetMetric D c x.1.1)) x.2, 0)

/-- Same field for area and metric; CLE independently decorates that field. -/
def targetJointMeasure (D : ST2.DGMetric) (c : ℝ≥0) : Measure ST3.JointWithMesh :=
  ((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map
    (targetObservation D c)

def targetDistanceLaw (D : ST2.DGMetric) : Measure ℝ :=
  (ST2.Pcrit : Measure ST2.State).map (fun x =>
    ST2.criticalMetric D x.1 (ST2.standardMarks 0, ST2.standardMarks 1))

/-- Index n means the positive edge count n+1. -/
def finiteCalibration (D : ST2.DGMetric) : ℕ → ℝ :=
  calibratedSequence (fun n => sampledDistanceLaw ⟨n+1, Nat.succ_pos n⟩)
    (targetDistanceLaw D)

example {n : ℕ+} (s : Sample n) : 0 ≤ sampledDistance s := by
  exact Nat.cast_nonneg _
example (D : ST2.DGMetric) (h : ST2.HMinusOne) : targetMetric D 0 h = 0 := by
  ext p
  simp [targetMetric]
example (D : ST2.DGMetric) : finiteCalibration D 0 =
    calibrationRoot (sampledDistanceLaw 1) (calibrationResponse (targetDistanceLaw D) 1) := rfl

end CriticalFK.S22
