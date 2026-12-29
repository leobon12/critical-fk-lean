import CriticalFK.I01DefsRawStages
import CriticalFK.I01DefsSurface
import CriticalFK.I01DefsChartReadouts
import CriticalFK.I01DefsActualSurface
import CriticalFK.I01DefsMixedPair

/-! ONE law of the embedded input. The paper has one limit, "the" critical sphere with its exploration
(pp. 124--125, 145). `IsRawChartExtraction` fixes only the class of the law of sphere and height; statements which compare
an extraction with extractions at OTHER sizes get the hypothesis `IsSharedInput (inputLaw x)`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.I01

/-- One stage (finite map, chart in both directions, sphere, height) with the embedded input. -/
abbrev FullStage := RawStage × SurfaceInput

def stageRead {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : FullStage :=
  (rawStage y j ω,surfaceInput y ω)

/-- The law of the embedded input (tree, sphere, loops, marks, height, places) of an extraction. -/
def inputLaw {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Measure SurfaceInput :=
  x.primary.law.map (surfaceInput x)

/-- An extraction all of whose subsequences are extractions, with input law Λ; the birth past and the sources are random
variables. These are the clauses which one needs to move an extraction to another sample space. -/
structure IsClosedExtraction (Λ : Measure SurfaceInput) {Ω : Type} [m : MeasurableSpace Ω] (y : RawSurfaceData Ω) :
    Prop where
  past : ∀ a, primaryPast y.primary a ≤ m
  sources : Measurable fun ω => (y.primary.limit ω).sources
  closed : ∀ s, StrictMono s → IsRawChartExtraction (y.restrict s)
  law : y.primary.law.map (surfaceInput y) = Λ

/-- Sizes in A: every sequence tending to infinity has a subsequence, with the first N places kept, along which there is
an extraction over Λ whose stage of size P has the law J P, the same for all sequences ("One coupling for each size", p. 145). -/
def StageSupply (Λ : Measure SurfaceInput) (J : ℝ → Measure FullStage) (A : Set ℝ) : Prop :=
  ∀ (P : ℕ → ℝ) (N : ℕ), (∀ j, 0 < P j ∧ P j ∈ A) → Tendsto P atTop atTop →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (y : RawSurfaceData Ω) (r : ℕ → ℕ),
      StrictMono r ∧ (∀ j < N, r j = j) ∧ IsClosedExtraction Λ y ∧ y.primary.scale = P ∘ r ∧
      ∀ j, y.primary.law.map (stageRead y j) = J (P (r j))

def wholeSizes : Set ℝ := range fun n : ℕ => (n : ℝ)

/-! What the input shows in the chart g. -/

/-! `MarkedTarget`, `markedTarget`: `I01DefsMixedPair`. -/

/-- The point 0 of the chart g lies on the blue side of the central loop. In the chart `marks` this is `markBlue`. -/
def chartBlue (g : ReadChart) (s : S09.SphereMarked) : Prop :=
  (if g = .marks then s.1.2 0 else pt 0) ∈ S08.sideDomain s.2.1 s.2.2

/-- The closed set whose code is v.2.2 a: the points outside all unions of balls which the cell a does not meet. -/
def cellSet (v : SurfaceInput) (a : S12.Address) : Set ST1.Sphere := {z | ∀ i, z ∈ ballUnion i → v.2.2 a i = true}

/-- The places of all cells in the chart g. -/
def chartCells (g : ReadChart) (v : SurfaceInput) : Placements := fun a i =>
  decide (gaugeMap g v.2.1.1.1 '' cellSet v a ∩ ballUnion i).Nonempty

/-- State, loops, central loop with its blue side and height; tree and places of the cells: all in ONE chart, without the
three points which belong to the other chart. -/
abbrev View := MarkedTarget × S12.PrimaryInput × Placements

def viewOf (g : ReadChart) (v : SurfaceInput) : View :=
  ((gaugeTarget g v.2.1.1.1,(gaugeLoop g v.2.1.1,decide (chartBlue g v.2.1.1)),v.2.1.2),v.1,chartCells g v)

/-- Area of the side of the central loop which contains ∞ (the red side in the chart `sphere`). -/
def redMass (w : MarkedTarget) : ℝ≥0∞ := (w.1.1.2 : Measure ST1.Sphere) (S08.sideDomain w.2.1.1 true)

/-- The third area mark lies on the red side of the central loop, that is with the point ∞ of the chart `sphere`. -/
def thirdRed : Set EmbeddedPart := {E | E.1.1.1.2 2 ∈ S08.sideDomain E.1.1.2.1 true}

/-- The points 0, 1, ∞ of the chart `sphere` are an ordinary frame on the event "third mark red" (K35, text of P1637).
WHY NOT EQUAL LAWS of the two views: in the chart `sphere` the blue side is the bounded one (`z.2.2 = false` in
`pairContinuumClass`), so ∞ is always on the red side; the third area mark is on the blue side with positive probability.
WHY TRUE (pp. 95, 124--125): given the surface with its tree the three marks are independent area points, and the frame is a
fresh triple of this kind under the condition that its third point is red. The condition has probability `redMass`, which
the view shows; without it frame and marks have the same law.
WHY NEEDED (p. 146): `IsNeutralEmbedding` allows every kernel for the embedding given the tree. Without this clause the
chart `sphere`, in which the quantiles stand, could show other kernels than the chart `marks`, in which the shells are read. -/
def EvenRed (Λ : Measure SurfaceInput) : Prop :=
  (Λ.map (viewOf .sphere)).withDensity (fun w => redMass w.1) = (Λ.restrict {v | v.2 ∈ thirdRed}).map (viewOf .marks)

/-- Λ is a law of the limit for maps of all sizes at once, with one stage law for each size (pp. 124--125: the limit
does not depend on the sizes; p. 145: the couplings are chosen before the quantiles). It is a hypothesis, because the
clauses on cells, loops and areas do not give it: they survive when an arc of the gasket which meets no child cell is
collapsed to a point, and only the law of the field excludes this. Second clause (K35): the chart
`sphere` is an ordinary frame on the event "third mark red". Third clause (K43): the three
marks are free area points. Fourth clause (K44): the exact law of sphere, central loop, colour and height (`I01DefsMixedPair`), because the
class of null sets does not fix the chances of the central loop. -/
def IsSharedInput (Λ : Measure SurfaceInput) : Prop :=
  (∃ J : ℝ → Measure FullStage, StageSupply Λ J wholeSizes) ∧ EvenRed Λ ∧ FreeMarks Λ ∧ P1816.MixedPair Λ

end CriticalFK.I01
