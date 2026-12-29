import CriticalFK.P11CircleMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P11

/-- The circle density tested against a fixed continuous function is a
Borel function of the distribution, at every radius. -/
theorem measurable_circle_integral (γ ε : ℝ) (φ : C(ℂ, ℝ)) :
    Measurable (fun h : PlaneField => ∫ z : ℂ, φ z *
      (ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg h ε z))) := by
  have hm : Measurable (fun p : PlaneField × ℂ => φ p.2 *
      (ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg p.1 ε p.2))) :=
    (φ.continuous.measurable.comp measurable_snd).mul
      ((((LQGMetric.measurable_circleAvg.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).const_mul γ).exp).const_mul _)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Almost-sure full-radius convergence implies convergence in probability.
The countable generation of the radius filter retains all real radii. -/
theorem circle_inMeasure_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : ℝ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ ε, AEStronglyMeasurable (f ε) P)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun ε => f ε ω) (𝓝[>] (0 : ℝ)) (𝓝 (g ω))) :
    TendstoInMeasure P f (𝓝[>] (0 : ℝ)) g := by
  intro δ hδ
  apply Filter.tendsto_iff_seq_tendsto.2
  intro x hx
  exact (tendstoInMeasure_of_tendsto_ae (fun n => hf (x n))
    (ha.mono fun ω hω => hω.comp hx)) δ hδ

end CriticalFK.P11
