import CriticalFK.S20DefsReference
import CriticalFK.S19DefsTree

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.S20

deriving instance Countable for S08.SlotFrame

instance : MeasurableSpace (List S08.RawMove) := ⊤
instance : MeasurableSingletonClass (List S08.RawMove) := ⟨fun _ => trivial⟩

/-- The admissible prior records preceding WORDS and polygon skeletons.
There is deliberately no field for an earlier helper's complete filling. -/
structure HelperHistory where
  mainWord : F14.Word
  retainedMainBlocks : List (RawBlock DiskPayload)
  queriedSeams : List SeamChunk
  earlierWords : List F14.Word
  skeletons : List S08.SlotFrame
  originalSeeds : List ℕ
  unusedPerimeters : List ℕ
  available : Bool
  startingPerimeter : ℕ
  deriving Countable

instance : MeasurableSpace HelperHistory := ⊤
instance : DiscreteMeasurableSpace HelperHistory := ⟨fun _ => trivial⟩

/-- Original-law observations at each of at most 2d adaptive prescriptions.
These are data, not assumed conditional-freshness or likelihood facts. -/
structure HelperKernelExperiment (d : ℕ) where
  historyLaw : Fin (2 * d) → Measure HelperHistory
  unusedJoint : Fin (2 * d) → Measure (HelperHistory × S19.FillingState)
  augmentedWordJoint : Fin (2 * d) → Measure (HelperHistory × List S08.RawMove)

def unusedFillingKernel : Kernel HelperHistory S19.FillingState :=
  S13.kernelOrZero (fun h => S19.freshFillingState h.unusedPerimeters)

def helperRawKernel : Kernel HelperHistory (List S08.RawMove) :=
  S13.kernelOrZero (fun h =>
    (S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget h.startingPerimeter)).map
      List.ofFn)

def emptyHelperHistory : HelperHistory := ⟨[], [], [], [], [], [], [], false, 0⟩
def zeroHelperExperiment (d : ℕ) : HelperKernelExperiment d :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

example : emptyHelperHistory.earlierWords = [] := rfl
example (d : ℕ) : Nonempty (HelperKernelExperiment d) := ⟨zeroHelperExperiment d⟩

end CriticalFK.S20
