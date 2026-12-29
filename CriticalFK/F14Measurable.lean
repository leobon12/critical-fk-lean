import CriticalFK.F14DiskDefinitions
import Mathlib.Tactic.DeriveCountable
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

namespace CriticalFK.F14

deriving instance Countable for Side
deriving instance Countable for Step
deriving instance Countable for DiskCode

/-- All subsets of the countable code space are measurable. -/
instance : MeasurableSpace DiskCode := ⊤
instance : DiscreteMeasurableSpace DiskCode := ⟨fun _ => trivial⟩

/-- The full ring-marked word also has the discrete sigma algebra. -/
instance : MeasurableSpace Word := ⊤
instance : DiscreteMeasurableSpace Word := ⟨fun _ => trivial⟩

theorem segment_word_measurable (p t : ℕ) :
    Measurable (fun d : DiskCode => (runSegment p t d).word) := by
  intro s hs
  trivial

end CriticalFK.F14
