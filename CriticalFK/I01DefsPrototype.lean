import CriticalFK.I01DefsWalks
import CriticalFK.I01DefsExtraction
import CriticalFK.S15DefsPrototype
import CriticalFK.S01DefsLocalLaws

/-! A fixed ordinary finite experiment. The Palm point is an interface-link
occurrence, not a new map. Unconditioning the area uses the EXACT S03 ring
prefactor; the resulting probability and two-disk identification are obligations. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

abbrev PalmSample := Σ k : ℕ, FiniteSample k × ST1.Flag (ST4.size k)

instance : MeasurableSpace PalmSample := inferInstanceAs (MeasurableSpace
  (Σ k : ℕ, FiniteSample k × ST1.Flag (ST4.size k)))

/-- Counting link starts is deliberate. The weight below already cancels
both the 4n rerooting factor and the 1/(k+l) loop-start average. -/
def palmSource : Measure PalmSample :=
  Measure.sum fun k => ((finiteLaw k).prod Measure.count).map (Sigma.mk k)

def markedLoop (x : PalmSample) : S03.MarkedLoop (ST4.size x.1) :=
  let M := ST1.representative x.2.1.1.1
  ⟨x.2.1.1.1, (ST1.interfaceGraph M.1.val M.2).connectedComponentMk x.2.2,
    x.2.2, rfl⟩

def palmBlue (x : PalmSample) : ℕ :=
  S03.bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop

def palmRed (x : PalmSample) : ℕ :=
  S03.redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop

/-- The end marks lie on opposite sides of this particular physical loop.
All three marks remain the original area samples in the source law. -/
def OppositeEnds (x : PalmSample) : Prop :=
  let M := ST1.representative (markedLoop x).map
  let B := S03.blueSide M (markedLoop x).loop
  (x.2.1.1.2.val 0 ∈ B ∧ x.2.1.1.2.val 2 ∉ B) ∨
    (x.2.1.1.2.val 2 ∈ B ∧ x.2.1.1.2.val 0 ∉ B)

/-- Smooth positive mixing density on every positive perimeter interval. -/
def perimeterDensity (P : ℝ) (k : ℕ) : ℝ :=
  if 0 < P ∧ 0 < k then Real.exp (-((k:ℝ)/P) - P/k) / P else 0

/-- Algebraic cancellation of S03.ringPrefactor, BEFORE conditioning the marks.
No asymptotic equivalent is used in this definition. -/
def palmWeight (P : ℝ) (x : PalmSample) : ℝ≥0∞ :=
  if x.2.2.2 = false ∧ 0 < palmBlue x ∧ S03.centralWindow (palmBlue x) (palmRed x)
  then ENNReal.ofReal (perimeterDensity P (palmBlue x) * S03.normalizedZ (x.1+1) /
    (4*(x.1+1)*S03.f (palmBlue x)*S03.f (palmRed x))) else 0

def ordinaryWeight (P : ℝ) (x : PalmSample) : ℝ≥0∞ :=
  if OppositeEnds x then palmWeight P x else 0

def ordinaryLaw (P : ℝ) : Measure PalmSample :=
  S15.weightedPrototype palmSource (ordinaryWeight P)

/-- Both prototypes use a fixed band away from 0, 1, infinity, and the plane without
the area marks 0 and 1 as their ordinary chart (the third mark is infinity). Only there
is the field locally absolutely continuous, so only there is its local metric specified.
The base point 10 is the centre of the prototype shell. Geometry is chosen before all limits. -/
def prototypeChart : WalkChart := ⟨S01.sampledPlaneWindow, ⟨10, by
  have h : (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
    change interior _ = _
    exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq
  change (10 : ℂ) ∈ (S01.sampledPlaneWindow : Set ℂ)
  rw [h]
  norm_num⟩⟩

def shellGeometry : S15.ShellGeometry :=
  ⟨1, 2, 1/4, 4, 1/100, 2, 20, 0⟩

def prototypeShell : S15.Shell := ⟨10, 1, 0, 0⟩

/-- All original primal walks, on the same Palm map. There is no finite-size
index in this reader: the size is a coordinate of the Palm sample. -/
def palmPassage : S17.PassageData PalmSample prototypeChart.1 (fun _ => WalkCode) where
  available x _ w := walkAvailable x.2.1 w prototypeChart
  draw x _ w := walkDraw x.2.1 w prototypeChart
  edges _ _ w := w.steps.length
  vertex x _ w := walkVertex x.2.1 w prototypeChart
  part _ := WalkCode.part
  reverse _ := WalkCode.reverse
  denominator _ := 1

def windingLaw (j : ℕ) : Measure ℝ≥0∞ :=
  (ordinaryLaw ((2:ℝ)^j)).map
    (fun x => S17.windingCost palmPassage x 0 shellGeometry prototypeShell)

def traversalLaw (j : ℕ) : Measure ℝ≥0∞ :=
  (ordinaryLaw ((2:ℝ)^j)).map
    (fun x => S17.traversalCost palmPassage x 0 shellGeometry prototypeShell)

/-- Numerical levels are explicit choices; their allowed range is established
by the earlier shell-cover statement, before the metric bootstrap. -/
structure QuantileLevels where
  upper : ℝ
  lower : ℝ

def QuantileLevels.Positive (e : QuantileLevels) : Prop :=
  0 < e.upper ∧ e.upper < 1 ∧ 0 < e.lower ∧ e.lower < 1

def quantileSequence (e : QuantileLevels) : ℕ → ℝ := S18.A windingLaw e.upper

def costUnit (e : QuantileLevels) (n : ℕ) : ℝ :=
  S18.scale (quantileSequence e) (S03.B (n+1))

/-- A genuine S18 adapter. The finite laws defining A are independent of the
particular area-one coupling used to read local comparisons. -/
def quantiles {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (e : QuantileLevels) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) :
    S18.QuantileInput Unit Ω prototypeChart.1 (fun _ => WalkCode) where
  winding := windingLaw
  traversal := traversalLaw
  εU := e.upper
  εL := e.lower
  ξ := ξ.val
  comparison _ := comparison x.law x.index x.finite prototypeChart
    (costUnit e ∘ x.index) ξ D x.state
  index _ j := S18.dyadicIndex (S03.B (x.index j+1))

@[simp] theorem quantiles_a {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (e : QuantileLevels) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) :
    (quantiles x e ξ D).a = quantileSequence e := rfl

theorem costUnit_pos (e : QuantileLevels) (n : ℕ) : 0 < costUnit e n :=
  S18.A_pos ..

theorem shellGeometry_valid : shellGeometry.Valid := by
  norm_num [shellGeometry, S15.ShellGeometry.Valid]

end CriticalFK.I01
