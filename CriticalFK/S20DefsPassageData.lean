import CriticalFK.S20DefsObservations
import CriticalFK.S20DefsCertificates

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S20

instance : MeasurableSpace TransferKind := ⊤
instance : MeasurableSpace S21.Bit := ⊤

/-- Observations in one joint typical-scale extraction. Every auxiliary
observable belongs to the SAME sample. They are not independently resampled.
The owner supplies the actual aperture and helper readers. -/
structure PassageObservation where
  main : TangentRecord
  helper : TangentRecord
  transfer : TransferKind
  protectedDirection : S21.Bit
  crossingDistance : ℝ≥0∞
  exteriorMargin : ℝ≥0∞
  helperStartPerimeter : ℝ≥0∞
  helperStartOffset : ℝ
  helperExecutedTime : ℝ≥0∞
  accessible : Bool
  earlierConsumption : Bool
  sourceDistances : Fin 2 → ℝ≥0∞
  ladderError : ℝ≥0∞

instance : MeasurableSpace PassageObservation :=
  MeasurableSpace.comap (fun x =>
    (x.main, x.helper, x.transfer, x.protectedDirection, x.crossingDistance, x.exteriorMargin,
      x.helperStartPerimeter, x.helperStartOffset, x.helperExecutedTime,
      x.accessible, x.earlierConsumption, x.sourceDistances, x.ladderError)) inferInstance

def Protected (x : PassageObservation) : Prop := x.exteriorMargin = ∞
def UnchargedProtected (x : PassageObservation) : Prop :=
  ExactlyOnePositive x.main ∧ Protected x ∧
    (x.transfer = .initialWall ∨ x.accessible = true ∧ HelperTwoDips x.helper)

/-- The law is the joint law of the selected, actual main and helper records.
`windowLaw` retains finite off-center restrictions; `rawWindowLaw` is supplied
by the S08 raw Cauchy reader, including both left/right states and all coordinates. -/
structure TangentSystem (Ω : Type*) [MeasurableSpace Ω] where
  scales : ScaleParameters
  mainExperiment : MainExperiment Ω
  limitLaw : Measure PassageObservation
  shiftLaw : Measure (ℤ → Fin scales.moment → TangentRecord)
  nearLinkEvent : ℕ → ℝ → ℝ → Set ((Ω × (Fin scales.moment → ℤ)) × ℤ)
  /-- Each index is a single jointly retained finite collection, not a product
  of candidate helper payloads. -/
  passageLaw : ℕ → Measure PassageObservation

abbrev WindowObservation := (Bool → Fin 2 → ℝ) × (Bool → ℝ≥0 → Fin 2 → ℝ)
abbrev HelperWindowObservation := (Fin 2 → ℝ) × (ℝ≥0 → Fin 2 → ℝ)

def windowDuration (j : ℕ) : ℝ≥0 := Real.toNNReal (windowOuter j - windowInner j)

def localWindow (w : TangentRecord) (j : ℕ) : WindowObservation :=
  (fun b a => (w.offsets j b a).toReal,
    fun b t a => w.windows j b (min t (windowDuration j)) a)

def localHelperWindow (w : TangentRecord) (j : ℕ) : HelperWindowObservation :=
  (fun a => (w.offsets j true a).toReal,
    fun t a => w.windows j true (min t (windowDuration j)) a)

/-- Lebesgue initial translations have smooth density one. On compact boxes
this reference is equivalent to any strictly positive smooth probability density.
The Cauchy normalization is exactly S08/S07's du/(2u^2) per coordinate. -/
def rawWindowReference (j : ℕ) : Measure WindowObservation :=
  ((Measure.pi (fun _ : Bool => Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)))).prod
    (Measure.pi (fun _ : Bool => S08.rawVectorLaw))).map
      (fun z => (z.1, fun b t a => z.2 b (min t (windowDuration j)) a))

def rawHelperWindowReference (j : ℕ) : Measure HelperWindowObservation :=
  ((Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).prod S08.rawVectorLaw).map
    (fun z => (z.1, fun t a => z.2 (min t (windowDuration j)) a))

def boundedPositions (w : TangentRecord) (j : ℕ) (M : ℝ) : Prop :=
  ∀ b a, (-M : EReal) ≤ w.offsets j b a ∧ w.offsets j b a ≤ (M : EReal)

def mainWindowLaw {Ω : Type*} [MeasurableSpace Ω] (S : TangentSystem Ω)
    (j : ℕ) (M : ℝ) : Measure WindowObservation :=
  (S.limitLaw.restrict {x | FiniteCore x.main ∧ boundedPositions x.main j M}).map
    (fun x => localWindow x.main j)

def helperWindowLaw {Ω : Type*} [MeasurableSpace Ω] (S : TangentSystem Ω)
    (j : ℕ) (M : ℝ) : Measure HelperWindowObservation :=
  (S.limitLaw.restrict {x | x.accessible = true ∧ FiniteCore x.helper ∧
    boundedPositions x.helper j M}).map (fun x => localHelperWindow x.helper j)

/-- A finite closed-star reader of the actual synthetic comparison. There
are no existence, pairing, degree, or cost bounds in this bundle. -/
structure SyntheticGeometry (M Ω : Type*) [MeasurableSpace M] [Countable M] [MeasurableSpace Ω] where
  passage : PassageModel M
  law : Measure Ω
  realization : ℕ → Ω → M
  pieces : Ω → NearFarPieces ST1.Sphere
  strictBuffers : Set Ω
  corridor : Ω → Set ST1.Sphere
  separator : ℕ → Ω → SeparatorCertificate
  flagDiameter : ℕ → Ω → ℝ
  capComparison : ℕ → Ω → C(ST1.Sphere, ST1.Sphere)
  nearPoint : Ω → ST1.Sphere
  farPoint : Ω → ST1.Sphere
  nearLift : ℕ → Ω → ST1.Sphere
  farLift : ℕ → Ω → ST1.Sphere
  capTrace : ℕ → Ω → Set ST1.Sphere
  mainOpen : Ω → Set ST1.Sphere
  cappedLoop : ℕ → Ω → C(unitInterval, ST1.Sphere)
  limitingLoop : Ω → C(unitInterval, ST1.Sphere)

/-- The exact incidence/tip reader is external: S08 owns the finite surgery.
This record merely records its observed Tutte paths and recursive-root access. -/
structure TipObservation where
  movePortions : List ℕ
  rootPortions : List ℕ
  attachmentPortions : List ℕ
  finalTransitionIncluded : Bool
  rootIncidentToPinch : Bool
  deriving Countable

def emptyTip : TipObservation := ⟨[], [], [], true, true⟩
example : emptyTip.movePortions.length = 0 := rfl
example (x : PassageObservation) (h : Protected x) : x.exteriorMargin = ∞ := h

end CriticalFK.S20
