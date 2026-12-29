import CriticalFK.F13FiniteRepresentation
import CriticalFK.F13SphereRepresentation
import CriticalFK.P60
import CriticalFK.P02MetricInput

/-! The representations needed by Corollary 1.3, from earlier named statements. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.F13

theorem GHPRepresentations_of (hFinite : ST4.FiniteSetup)
    (h6 : S01.P2_6) (h9 : S01.P2_9) (hm : S02.P2_16) :
    ST4.GHPRepresentations := by
  constructor
  · intro n M
    exact ⟨degreeMeasure_probability M,
      finiteMM_represents M (hFinite.2.1.2.2.2.2.1 n M)⟩
  · intro ξ D hD
    exact ((P60.TargetAll_of h6 h9 P02.U2_6_metric_input_of hm ξ D hD).1.completion).mono fun s hs =>
      sphereMM_represents s.2 _ (sphereMetricCode_of_completion hs)

end CriticalFK.F13
