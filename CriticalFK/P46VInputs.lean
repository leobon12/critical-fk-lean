import CriticalFK.P49EndsLimit
import CriticalFK.P49Scalar
import CriticalFK.P48Pullback
import CriticalFK.P65EndsAreSamples
import CriticalFK.P64Main
import CriticalFK.P63Main
import CriticalFK.P94Convergence
import CriticalFK.P47Limit
import CriticalFK.P43LateralMoment
import CriticalFK.F12S01Sphere
import CriticalFK.P53TransferAssembly

/-! Closed predecessors for the compact-window end-chart law. -/
namespace CriticalFK.P46

theorem compact_chart_local_limits : S01.L2_2 :=
  P53.L2_2_of P94.E2_1_proved
    (P62.U2_1_SHZero_of P56.A3_Masses_of P59.E1_Existence_of P59.E3_SH_of)

theorem compact_chart_end_law (h6 : S01.P2_6) : S01.P2_6_ends := by
  have h25 := P47.L2_5_of P94.E2_1_proved
  have hE := P47.E2_5_of h25
  exact P49.P2_6_ends_of
    (P65.EndsAreSamples_of (P64.Reroot_of P63.Rooted_of) h6.1)
    h6 F12.L2_3_of h25 hE
    (P49.U2_4_Scalar_of hE P43.U2_1_Lateral_of h25) P48.U2_4_Pullback_of

end CriticalFK.P46
