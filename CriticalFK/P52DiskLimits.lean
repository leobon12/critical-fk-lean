import CriticalFK.P52DiskClass
import CriticalFK.P47LocalGood

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem diskLimits (H : L2_2) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    CriticalLimits (diskWindow z r) (diskLaw z r) :=
  (H _ _ (disk_probability z hr) (disk_localAC z hr)).1

theorem referenceLimits (H : L2_2) : CriticalLimits ⊤ wholePlaneLaw :=
  (H _ _ wholePlane_probability wholePlane_localAC).1

theorem diskStatement (H : L2_2) : E2_1 := by
  refine ⟨⟨P47.chaosSubsequence_strictMono, ?_⟩, fun z r hr => ?_⟩
  · exact (referenceLimits H).2.1.mono fun h hh =>
      ⟨criticalChaos h, P47.limit_of_goodChaos ⟨0, trivial⟩ hh⟩
  · have h := diskLimits H z hr
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

#print axioms diskStatement
end CriticalFK.P52
