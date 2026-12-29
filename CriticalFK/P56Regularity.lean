import CriticalFK.S31StatementsCircles
import IGBlueprint.Lib.N76_1FinGood
import IGBlueprint.Lib.N76_1ScalarReadings

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56
open S31 IGBlueprint.Lib.N76_1Fin IGBlueprint.Lib.N76_1CirclePatch

theorem measurable_circle (U : Window) :
    Measurable (fun p : Fld U × ℂ × ℝ => circle p.1 p.2.1 p.2.2) := by
  exact (IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.neg.exp))

theorem circle_interior {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ}
    (hA : Admissible z r K t₀) {x : ℂ} (hx : x ∈ K) {s : ℝ} (hs : t₀ ≤ s) :
    (x, Real.exp (-s)) ∈ circleDomain (S01.diskWindow z r) := by
  refine ⟨Real.exp_pos _, (Metric.closedBall_subset_closedBall ?_).trans (hA.2.2.2.2 x hx)⟩
  have he : Real.exp (-s) ≤ Real.exp (-t₀) := Real.exp_le_exp.mpr (neg_le_neg hs)
  linarith [Real.exp_pos (-t₀)]

/-- The raw representative is continuous on one event, for all available circles. -/
theorem A3_Regularity_of : CriticalFK.S31.A3_Regularity := by
  intro z r _
  refine ⟨measurable_circle _, fun K t₀ hA => ?_⟩
  filter_upwards [step_chart (S01.diskWindow z r) Metric.isBounded_ball] with h hh
  have hc : ContinuousOn (fun p : ℂ × ℝ => quantumCircle h p.1 p.2)
      (circleDomain (S01.diskWindow z r)) := (raw_id hh).circleGood.2
  have hf : Continuous (fun p : ℂ × ℝ => (p.1, Real.exp (-p.2))) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd.neg)
  have hcomp := hc.comp hf.continuousOn
    (show MapsTo (fun p : ℂ × ℝ => (p.1, Real.exp (-p.2))) (K ×ˢ Ici t₀)
      (circleDomain (S01.diskWindow z r)) from fun p hp => circle_interior hA hp.1 hp.2)
  simpa only [S31.circle, Function.comp_def] using hcomp

theorem measurable_circle_eval {U : Window} (x : ℂ) (s : ℝ) :
    Measurable (fun h : Fld U => circle h x s) := by
  have hm : Measurable (fun h : Fld U => (h, x, s)) :=
    measurable_id.prodMk measurable_const
  simpa only [Function.comp_def] using (measurable_circle U).comp hm

end CriticalFK.P56
