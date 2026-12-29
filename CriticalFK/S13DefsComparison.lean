import CriticalFK.S13DefsBlocks
import CriticalFK.S03DefsUnits

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.S13

/-- Completion by ambient null sets of the sigma algebra of an observation.
The ambient law is fixed; this is not completion under an unrelated marginal. -/
def completedObservationSigma {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (f : Ω → Y) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | ∃ B : Set Y, MeasurableSet B ∧
    ∀ᵐ ω ∂μ, (ω ∈ A ↔ f ω ∈ B)}

theorem completedObservationSigma_congr {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω) (f g : Ω → Y)
    (h : f = g) : completedObservationSigma μ f = completedObservationSigma μ g := by
  cases h
  rfl

/-- Every factor that must be accounted for in the finite peeling calculation.
Products within a category retain the chronological occurrence multiplicity. -/
inductive DensityFactor where
  | durationDensity | designatedJumpMass | orderedTimeCount | chunkSubdivision
  | freshMarkDensity | activePerimeterRatio | diskRingWeight | geometricTilt
  | nuisanceRunLikelihood | nuisanceBridgeEndpoint | projectedFiberNormalizer
  | completionFiberNormalizer | latticeCovolume | overallNormalization
  deriving DecidableEq

instance : Fintype DensityFactor :=
  ⟨{.durationDensity, .designatedJumpMass, .orderedTimeCount, .chunkSubdivision,
    .freshMarkDensity, .activePerimeterRatio, .diskRingWeight, .geometricTilt,
    .nuisanceRunLikelihood, .nuisanceBridgeEndpoint, .projectedFiberNormalizer,
    .completionFiberNormalizer, .latticeCovolume, .overallNormalization},
    by intro f; cases f <;> simp⟩

/-- Exact support restrictions; strict/localized restrictions are not the only
ones. Singleton interfaces and residue classes remain exact at every size. -/
inductive AssemblyConstraint where
  | legalOccurrenceGluing | signsAndOrientations | residueClass | commonSlot
  | viableInterface | survival | forkAndRestart | markOrder | localization
  deriving DecidableEq

structure DensityLedger (Ω : Type*) where
  actualMass : Ω → ℝ≥0∞
  referenceMass : Ω → ℝ≥0∞
  factor : DensityFactor → Ω → ℝ≥0∞
  allowed : AssemblyConstraint → Ω → Prop

def DensityLedger.enumeratedWeight {Ω : Type*} (D : DensityLedger Ω) (ω : Ω) : ℝ≥0∞ :=
  if ∀ c, D.allowed c ω then ∏ f, D.factor f ω else 0

example {Ω : Type*} (D : DensityLedger Ω) (ω : Ω)
    (h : ¬ D.allowed .residueClass ω) : D.enumeratedWeight ω = 0 := by
  unfold DensityLedger.enumeratedWeight
  exact if_neg (fun ha => h (ha .residueClass))

/-- Data of one common joint extraction, with a countable continuity localization.
E retains ALL payload arrays, not just the macro marginal. No convergence,
domination, tightness, or exhaustion is a field of this record. -/
structure DensityComparison (E S Z : Type*) [MeasurableSpace E] where
  reference : ℕ → Measure E
  actual : ℕ → Measure E
  referenceLimit : Measure E
  actualLimit : Measure E
  scales : E → S
  discrepancy : E → Z
  cutoff : ℕ → ℕ → E → ℝ≥0∞
  limitCutoff : ℕ → E → ℝ≥0∞
  weight : ℕ → ℕ → E → ℝ
  limitWeight : ℕ → S × Z → ℝ

def DensityComparison.localized {E S Z : Type*} [MeasurableSpace E]
    (D : DensityComparison E S Z) (m j : ℕ) : Measure E :=
  (D.actual j).withDensity (D.cutoff m j)

def DensityComparison.localizedLimit {E S Z : Type*} [MeasurableSpace E]
    (D : DensityComparison E S Z) (m : ℕ) : Measure E :=
  D.actualLimit.withDensity (D.limitCutoff m)

example {E S Z : Type*} [MeasurableSpace E] (D : DensityComparison E S Z) (m j) :
    D.localized m j = (D.actual j).withDensity (D.cutoff m j) := rfl

end CriticalFK.S13
