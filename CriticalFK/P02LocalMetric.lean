import CriticalFK.P02PastedCore
import CriticalFK.P02Weyl
import CriticalFK.P02Covariance

/-! Assembly of Lemma 2.10 and Proposition 2.14. The rational-disk construction
is chosen before any field law; its conull pasting event covers all subwindows.
Conformal covariance uses the all-charge library theorem and local law transfer. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem lemma_2_10 (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    ∃ M : MetricRule, LocalMetricSystem ξ D M := by
  obtain ⟨M, hM, hpaste⟩ := exists_localMetricCore ξ D hD
  have hcov := conformal_covariance_of_core ξ D hD M hM
  refine ⟨M, {
    measurable := hM.measurable
    similarity := fun U V a b _ hs => hcov U V (fun z => a * z + b) hs
    homogeneous := hM.homogeneous
    reference := hM.reference
    local_length := hM.local_length
    restriction := hM.restriction
    pasting := ?_
    weyl := weyl_of_core ξ D hD M hM
    simultaneous_pasting := hpaste }⟩
  intro Ω _ P _ U h hh
  filter_upwards [hpaste P U h hh] with ω hω
  simpa only [IGBlueprint.Lib.N21_2.restrictField_self] using hω U le_rfl

theorem proposition_2_14 (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricSystem ξ D M) :
    FixedConformalCovariance M :=
  conformal_covariance_of_local_system ξ D hD M hM

/-- The skeleton's selected version has all of Lemma 2.10's properties. -/
theorem L2_10_of : S02.L2_10 := by
  refine ⟨LocalACBridge_of, ?_⟩
  intro ξ D hD
  have hM : LocalMetricSystem ξ D (S02.localMetric ξ D) :=
    Classical.epsilon_spec (lemma_2_10 ξ D hD)
  refine ⟨hM, ?_⟩
  intro U V f _
  exact proposition_2_14 ξ D hD _ hM U V f.forward f.conformal

/-- Charge-two covariance for each fixed coordinate map, without hypotheses. -/
theorem P2_14_of : S02.P2_14 := P2_14_of_L2_10 L2_10_of

end CriticalFK.P02
