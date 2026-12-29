import CriticalFK.P53Gluing
import CriticalFK.P53ConformalClass
import CriticalFK.P53Covariance

/-! Critical limits transfer under pinned local absolute continuity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53

theorem L2_2_of (hE : CriticalFK.S01.E2_1) (hSH : CriticalFK.S01.U2_1_SHZero) :
    CriticalFK.S01.L2_2 := by
  intro U P hP hAC
  letI : IsProbabilityMeasure P := hP
  refine ⟨localAC_criticalLimits hE hSH hAC, ?_, ?_, ?_⟩
  · intro V hVU
    exact ⟨Lib.N2_3R.measurable_restrictField hVU,
      localAC_criticalChaos_restrict hE hAC hVU⟩
  · intro F hF
    exact localAC_add hAC (hF.of_le (by simp))
  · intro V f hf
    exact ⟨MoT.measurable_chg 2 hf.conf, localAC_chg hAC hf 2⟩

end CriticalFK.P53
