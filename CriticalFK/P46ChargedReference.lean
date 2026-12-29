import CriticalFK.P46FixedComparison
import CriticalFK.P51Probability
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Pinned and charged reference fields for the separated-sample comparisons. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02 S01

theorem gaussian_translation_density : SmoothTranslationDensity (gaussianPDFReal 0 1) := by
  refine ⟨?_, fun s => gaussianPDFReal_pos 0 1 s one_ne_zero,
    integrable_gaussianPDFReal 0 1, integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩
  unfold gaussianPDFReal
  fun_prop

theorem locallyAC_shift {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {U : Window} (h : Ω → Fld U) (hh : LocallyAC U P h)
    (c : Ω → ℝ) (hc : Measurable c) :
    LocallyAC U P (fun ω => shift (h ω) (c ω)) := by
  refine ⟨Lib.N25_2.measurable_shiftMap.comp (hh.1.prodMk hc), fun z hz => ?_⟩
  obtain ⟨r, hr, hsub, μ, hμp, hμ, hac⟩ := hh.2 z hz
  refine ⟨r, hr, hsub, μ, hμp, hμ, ?_⟩
  have hBU : disk z r ≤ U := Metric.ball_subset_closedBall.trans hsub
  simpa only [restrictField_shift_general hBU,
    moduloConstants_shift] using hac

theorem locallyAC_add_smooth
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Window} (h : Ω → Fld U) (hh : LocallyAC U P h)
    (F : ℂ → ℝ) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (points U)) :
    LocallyAC U P (fun ω => h ω + regular U F) := by
  have hm : Measurable (fun η : Fld U => η + regular U F) :=
    MoT.S03S2.meas_add measurable_id measurable_const
  have hmh := hm.comp hh.1
  haveI : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.1.aemeasurable).mpr inferInstance
  have H := P53.localAC_add ((LocalACBridge_of P U h hh.1).mpr hh)
    (hF.of_le (by norm_num))
  apply (LocalACBridge_of P U _ hmh).mp
  simpa only [Measure.map_map hm hh.1, Function.comp_def] using H

theorem contDiffOn_lognorm_deleted :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) := by
  apply ContDiffOn.log
  · exact contDiffOn_id.norm ℝ (fun z hz => (P50.mem_deleted z).mp hz)
  · exact fun z hz => norm_ne_zero_iff.mpr ((P50.mem_deleted z).mp hz)

def chargeOn (W : Window) (h : Fld W) : Fld W :=
  h + regular W (fun z => -(2 * Real.log ‖z‖))

theorem measurable_chargeOn (W : Window) : Measurable (chargeOn W) :=
  MoT.S03S2.meas_add measurable_id measurable_const

theorem charged_pinned_reference_locallyAC
    (W : Window) (hW : W ≤ deletedPlane) (ρ : Test W) :
    LocallyAC W wholePlaneLaw (fun h => chargeOn W (pin ρ (restrictField W h))) := by
  haveI : IsProbabilityMeasure wholePlaneLaw := P40.ReferenceObjects_of.1
  have hh : LocallyAC W wholePlaneLaw (fun h => restrictField W h) := by
    simpa only [restrictField_eq_restrictTo, id_eq] using
      locallyAC_wholePlane wholePlaneLaw id P40.ReferenceObjects_of.2.1 W
  have hp := locallyAC_shift wholePlaneLaw _ hh
    (fun h => -(restrictField W h ρ))
    (((LQGMetric.measurable_distOn_apply ρ).comp hh.1).neg)
  exact locallyAC_add_smooth wholePlaneLaw _ hp _
    (contDiffOn_const.mul (contDiffOn_lognorm_deleted.mono hW)).neg

end CriticalFK.P46
