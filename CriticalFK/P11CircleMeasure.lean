import CriticalFK.P11CircleReading
import IGBlueprint.Lib.N76_1Fin
import LQGMetric.Field.MeasurableAvg

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P11
open IGBlueprint.Lib IGBlueprint.Lib.N76_1Fin
open N76_1CirclePatch

attribute [local irreducible] pullAdd restrictField quantumCircle

theorem circleMeasure_integral (γ : ℝ) (g : PlaneField) {ε : ℝ} (hε : 0 ≤ ε)
    (f : ℂ → ℝ) :
    ∫ z, f z ∂circleMeasure γ g ε =
      ∫ z, (ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg g ε z)) * f z := by
  unfold circleMeasure
  apply GoodSample.integral_withDensity_ofReal
  · exact (((LQGMetric.measurable_circleAvg.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).const_mul γ).exp).const_mul _
  · intro z
    positivity

theorem circleMeasure_integral_local {V : Window} {g : PlaneField} {ε γ : ℝ}
    (hε : 0 < ε) (f : ℂ → ℝ)
    (hK : ∀ z ∈ tsupport f, closedBall z ε ⊆ points V)
    (he : ∀ z ∈ tsupport f, LQGMetric.circleAvg g ε z = quantumCircle (restrictField V g) z ε) :
    ∫ z, f z ∂circleMeasure γ g ε = ∫ z, f z ∂localArea γ (restrictField V g) ε := by
  rw [circleMeasure_integral γ g hε.le, localArea, weight,
    GoodSample.integral_withDensity_ofReal
      (((measurable_circle (restrictField V g) ε).const_mul γ).exp.const_mul _) (fun _ => by positivity),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      have hf : f z = 0 := image_eq_zero_of_notMem_tsupport fun hs => hz (hK z hs)
      rw [hf, mul_zero])]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  by_cases hz : z ∈ tsupport f
  · rw [he z hz]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

theorem chart_circle_area {U V : Window} {F : ℂ → ℂ} {b : ℂ → ℝ}
    {h : Fld U} (hh : ChartGood h) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U))
    (hb : ContinuousOn b (points V)) {g : PlaneField}
    (hg : restrictField V g = pullAdd V F b h) {γ : ℝ} {μ : Measure ℂ}
    (hA : AreaLimit γ (restrictField V g) μ) :
    vagueLocal (points V) (circleMeasure γ g) μ := by
  refine ⟨hA.1, hA.2.1, fun f hf hfc hfV => ?_⟩
  apply (hA.2.2 f hf hfc hfV).congr'
  obtain ⟨δ, hδ, hK⟩ := hfc.exists_cthickening_subset_open V.isOpen hfV
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hbV : ∀ z ∈ tsupport f, closedBall z ε ⊆ points V := fun z hz =>
    ((closedBall_subset_cthickening hz _).trans (cthickening_mono hε.2.le _)).trans hK
  exact (circleMeasure_integral_local hε.1 f hbV (fun z hz =>
    chart_circle_eq hh hF hi hm hb hg ⟨hε.1, hbV z hz⟩)).symm

end CriticalFK.P11
