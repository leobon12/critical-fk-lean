import CriticalFK.F12CylinderArea
import CriticalFK.F12S01Sphere
import CriticalFK.P02LocalMetric
import CriticalFK.P02MetricInput
import CriticalFK.P03Realization
import CriticalFK.P05Ceiling
import CriticalFK.P240Final
import CriticalFK.P35Slab
import CriticalFK.P43LateralMoment
import CriticalFK.P46Covariance
import CriticalFK.P46UniqueLength
import CriticalFK.P46VInputs
import CriticalFK.P47Limit
import CriticalFK.P47Normalization
import CriticalFK.P48Pullback
import CriticalFK.P49Scalar
import CriticalFK.P49ThreeConvergenceFactor
import CriticalFK.P51Main
import CriticalFK.P52DerivativeCylinder
import CriticalFK.P52NullSets
import CriticalFK.P54
import CriticalFK.P60
import CriticalFK.S01
import CriticalFK.S02
import CriticalFK.ST2Named
import CriticalFK.ST4Final
import CriticalFK.ST4Named

namespace CriticalFK.T11

theorem assembled
    (t_ST2_SubcriticalSetupAll : CriticalFK.ST2.SubcriticalSetupAll) :
    CriticalFK.ST4.T1_1_final := by
  have t_S01_L2_3 : CriticalFK.S01.L2_3 := CriticalFK.F12.L2_3_of
  have t_S01_E2_1 : CriticalFK.S01.E2_1 := CriticalFK.P35.critical_measure
  have t_S01_L2_5 : CriticalFK.S01.L2_5 := CriticalFK.P47.L2_5_of t_S01_E2_1
  have t_S01_E2_5 : CriticalFK.S01.E2_5 := CriticalFK.P47.E2_5_of t_S01_L2_5
  have t_S01_U2_1_Lateral : CriticalFK.S01.U2_1_Lateral := CriticalFK.P43.U2_1_Lateral_of
  have t_S01_U2_4_Scalar : CriticalFK.S01.U2_4_Scalar := CriticalFK.P49.U2_4_Scalar_of t_S01_E2_5 t_S01_U2_1_Lateral t_S01_L2_5
  have t_S01_U2_4_Pullback : CriticalFK.S01.U2_4_Pullback := CriticalFK.P48.U2_4_Pullback_of
  have t_S01_P2_6 : CriticalFK.S01.P2_6 := CriticalFK.P49.P2_6_factored_of t_ST2_SubcriticalSetupAll t_S01_L2_3 t_S01_L2_5 t_S01_E2_5 t_S01_U2_4_Scalar t_S01_U2_4_Pullback
  have t_S01_P2_6_ends : CriticalFK.S01.P2_6_ends := CriticalFK.P46.compact_chart_end_law t_S01_P2_6
  have t_S01_L2_7 : CriticalFK.S01.L2_7 := CriticalFK.P35.translated_slab_ac
  have t_S01_L2_2 : CriticalFK.S01.L2_2 := CriticalFK.P46.compact_chart_local_limits
  have t_S01_U2_1_Ceiling : CriticalFK.S01.U2_1_Ceiling := CriticalFK.P05.U2_1_Ceiling_proved
  have t_S01_U2_5_DerivativeCylinder : CriticalFK.S01.U2_5_DerivativeCylinder := CriticalFK.P52.U2_5_DerivativeCylinder_of t_S01_L2_2 t_S01_U2_1_Ceiling
  have t_S01_U2_5_NullSets : CriticalFK.S01.U2_5_NullSets := CriticalFK.P52.U2_5_NullSets_of t_S01_L2_2
  have t_S01_E2_3 : CriticalFK.S01.E2_3 := CriticalFK.F12.E2_3_of
  have t_S01_L2_8 : CriticalFK.S01.L2_8 := CriticalFK.P51.L2_8_of t_S01_L2_7 t_S01_U2_5_DerivativeCylinder t_S01_U2_5_NullSets t_S01_E2_1 t_S01_E2_5 t_S01_E2_3
  have t_S01_P2_9 : CriticalFK.S01.P2_9 := CriticalFK.P54.P2_9_of t_S01_P2_6 t_S01_P2_6_ends t_S01_L2_8 t_S01_L2_2 t_S01_U2_5_DerivativeCylinder
  have t_S02_U2_6_metric_input : CriticalFK.S02.U2_6_metric_input := CriticalFK.P02.U2_6_metric_input_of
  have t_S02_L2_10 : CriticalFK.S02.L2_10 := CriticalFK.P02.L2_10_of
  have t_S02_P2_14 : CriticalFK.S02.P2_14 := CriticalFK.P02.P2_14_of
  have t_S02_C2_15_sample_covariance : CriticalFK.S02.C2_15_sample_covariance := CriticalFK.P46.C2_15_sample_covariance_of t_S01_P2_6 t_S01_P2_9 t_S01_L2_8 t_S02_L2_10 t_S02_P2_14
  have t_S02_P2_16_realization : CriticalFK.S02.P2_16_realization := CriticalFK.P03.P2_16_realization_of t_S01_P2_6 t_S01_P2_9 t_S01_L2_8 t_S02_L2_10 t_S02_P2_14 t_S02_C2_15_sample_covariance
  have t_S02_P2_16_unique_length : CriticalFK.S02.P2_16_unique_length := CriticalFK.P46.P2_16_unique_length_of t_S02_P2_16_realization
  have t_S02_P2_16 : CriticalFK.S02.P2_16 := CriticalFK.S02.P2_16_of t_S02_P2_16_realization t_S02_P2_16_unique_length
  have t_ST4_T1_1_italic : CriticalFK.ST4.T1_1_italic := CriticalFK.P60.T1_1_italic_of t_S01_P2_6 t_S01_P2_9 t_S02_U2_6_metric_input t_S02_P2_16 t_S02_L2_10
  have t_ST4_SubcriticalApproximationValidity : CriticalFK.ST4.SubcriticalApproximationValidity := CriticalFK.P240.SubcriticalApproximationValidity_of
  have t_ST4_T1_1_final : CriticalFK.ST4.T1_1_final := CriticalFK.ST4.T1_1_final_of t_ST4_T1_1_italic t_ST4_SubcriticalApproximationValidity
  exact t_ST4_T1_1_final

end CriticalFK.T11
