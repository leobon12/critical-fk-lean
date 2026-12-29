import CriticalFK.P60Assembly
import CriticalFK.P60Subcritical

/-! Final assembly of the italic form of Theorem 1.1.
The only inputs are the earlier named statements appearing in the dependency map.
The common measurable local rule is obtained from L2.10. -/
noncomputable section
namespace CriticalFK.P60

theorem CriticalLawIsPcrit_of (h6 : S01.P2_6) (h9 : S01.P2_9)
    (hi : S02.U2_6_metric_input) (hm : S02.P2_16) : ST4.CriticalLawIsPcrit :=
  criticalLaw_from_readings h6 h9 hi hm (CriticalReadingsPcrit_of h9)
    (SubcriticalCircleReadings_of h6.1)

theorem TargetAll_of (h6 : S01.P2_6) (h9 : S01.P2_9)
    (hi : S02.U2_6_metric_input) (hm : S02.P2_16) : ST4.TargetAll :=
  targets_from_law (CriticalLawIsPcrit_of h6 h9 hi hm) hm

theorem T1_1_italic_of (h6 : S01.P2_6) (h9 : S01.P2_9)
    (hi : S02.U2_6_metric_input) (hm : S02.P2_16) (hl : S02.L2_10) : ST4.T1_1_italic :=
  italic_from_readings h6 h9 hi hm hl (CriticalReadingsPcrit_of h9)
    (SubcriticalCircleReadings_of h6.1)

end CriticalFK.P60
