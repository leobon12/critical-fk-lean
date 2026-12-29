import CriticalFK.I01DefsCommon
import CriticalFK.S16DefsLocality

/-! Section 8 reads the same finite graph observations as Section 7.
Protected blocks are a fixed, countable family of planar balls. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Includes the finite slack used before the limiting buffer is removed. -/
def testFootprint (q : ℕ) : Set ℂ :=
  closure (⋃ k : ℕ, pt ⁻¹' (tests q k).confinement)

def protectedBallCode (b : ℕ) : RationalBall :=
  (Encodable.decode b).getD (0,0,1)

def protectedBall (b : ℕ) : Set ℂ :=
  let q := protectedBallCode b
  Metric.closedBall ((q.1 : ℂ) + Complex.I * (q.2.1 : ℂ))
    (max 0 (q.2.2 : ℝ))

/-- An empty confinement has cost infinity. It pads a block without importing
a test supported outside the protected set. -/
def emptyTestIndex : ℕ := Encodable.encode (([],[],[]) : TestCode)

def protectedCoordinate (b q : ℕ) : ℕ :=
  if testFootprint q ⊆ protectedBall b then q else emptyTestIndex

def fieldExperiment {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (T : ℕ → ℝ) (h : HasFieldCompanion x) :
    S16.FieldKernelExperiment Ω (fun _ => WalkCode) where
  law := x.law
  realField ω := ST2.localField 2 (x.state ω).1
  imaginaryField := imaginaryCompanion x h
  array := observationArray x T
  coordinate := protectedCoordinate
  protectedSet := protectedBall

/-- The adapter only groups queries. It does not resample the graph or change
its normalization when the protected ball changes. -/
theorem fieldExperiment_array {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (T : ℕ → ℝ) (h : HasFieldCompanion x) (ω : Ω) :
    (fieldExperiment x T h).array ω = observationArray x T ω := rfl

theorem protectedCoordinate_exact (b q : ℕ)
    (h : testFootprint q ⊆ protectedBall b) : protectedCoordinate b q = q := by
  simp [protectedCoordinate,h]

end CriticalFK.I01
