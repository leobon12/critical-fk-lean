import CriticalFK.P59BoundaryLimits
import CriticalFK.P61BoundaryLimits
import CriticalFK.P242Chaos
import CriticalFK.P97Whitney
import CriticalFK.P98Limit
import CriticalFK.P98Tilt
import CriticalFK.P99Joint
import CriticalFK.P91Labels

/-! The critical parent boundary law, with its earlier chaos and disk-law
inputs discharged. These are law facts, not an inference that weak limits
of diffuse measures are diffuse. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149

theorem local_chaos : S04.U4_2_local_chaos :=
  P242.U4_2_local_chaos_of P59.S32_E1_Existence_of
    (P61.S32_F1_NoAtoms_of (P61.S32_F0_CellControl_of P59.S32_E2_Derivative_of))
    (P61.S32_F3_FullSupport_of
      (P61.S32_F2_PositiveProbability_of P59.S32_E5_WeightedJoint_of)
      (P61.S32_F2_LocalComparison_of P59.S32_E4_NearCritical_of)
      (P61.S32_F2_Scaling_of P59.S32_E4_NearCritical_of))

theorem untilted_limit : S04.U4_2_untilted_limit :=
  P98.U4_2_untilted_limit_of local_chaos P97.U4_2_whitney_of

theorem vanishing_tilt : S04.U4_2_vanishing_tilt :=
  P98.U4_2_vanishing_tilt_of untilted_limit

theorem disk_joint : S04.L4_4_joint :=
  P99.L4_4_joint_of untilted_limit vanishing_tilt

theorem critical_boundary_good {s : ℝ} (hs : 0 < s) :
    ∀ᵐ d ∂S04.diskLaw 2 s, S04.CircleLength d.2.2 s :=
  P91.critical_good local_chaos disk_joint hs

end CriticalFK.P149
