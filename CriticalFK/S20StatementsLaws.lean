import CriticalFK.S20DefsHelpers
import CriticalFK.S20DefsPassageData

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.S20

/-- Separate normalization obligations for the total raw-record measures.
from: E5_1, E3_3, the S03 Boltzmann normalization. -/
def RawRecordLaws : Prop :=
  IsProbabilityMeasure markedContentLaw ∧
  (∀ decorate : F14.Step × DiskPayload → RetainedMove DiskPayload,
    Measurable decorate ∧ IsProbabilityMeasure (retainedMoveLaw decorate)) ∧
  (∀ (sizes : Measure (ℕ × ℕ)) [IsProbabilityMeasure sizes],
    IsProbabilityMeasure (syntheticSource sizes))

/-- Separate unused-fallback and normalization facts; no measurability or
existence fact is hidden in S13's total kernel constructor.
from: E5_1, S03 disk probability, product-kernel measurability. -/
def HelperKernelFacts : Prop :=
  (∀ h, unusedFillingKernel h = S19.freshFillingState h.unusedPerimeters ∧
    IsProbabilityMeasure (unusedFillingKernel h)) ∧
  (∀ h, helperRawKernel h =
    (S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget h.startingPerimeter)).map
      List.ofFn ∧ IsProbabilityMeasure (helperRawKernel h))

/-- General finite independent-factor normalization, including all-dummy
records and unused helper coordinates. from: finite product measure rules. -/
def ReferenceNormalization : Prop :=
  ∀ {Raw : Type} [Countable Raw] (f : ReferenceFactors Raw),
    (∀ i, IsProbabilityMeasure (f.block i)) →
    (∀ i, IsProbabilityMeasure (f.offset i)) →
    IsProbabilityMeasure f.seam → IsProbabilityMeasure f.tags → f.dummyMass ≤ 1 →
    IsProbabilityMeasure (elementaryReference f)

/-- The declared sigma algebra really is the Borel algebra of the countable
product of local vector J1 paths and compactified coordinates. Observation
measurability is a separate obligation, not a pushforward convention.
from: S08 path-space measurability and countable product Borel facts. -/
def TangentMeasurability : Prop :=
  BorelSpace TangentRecord ∧
    ∀ t r P, Measurable (fun X : IntegerPath => observeTangent X t r P)

end CriticalFK.S20
