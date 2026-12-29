import CriticalFK.P575Plan
import CriticalFK.P576Far

/-! P1390 (Gap2 of the plan P575): behind the only positive half the aperture is not empty
and infinitely far from the base. The content is `P576.aperture_far`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1390

theorem Gap2_of : P575.Gap2 := by
  intro _ _ c buffers s interval hb hs hf φ ν hν a
  exact P576.aperture_far hb hs (P574.liftFacts c buffers s interval hs hf) hf hν a

end CriticalFK.P1390
