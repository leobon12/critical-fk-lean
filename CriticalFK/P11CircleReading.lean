import CriticalFK.P11LocalCircleBump
import CriticalFK.P11CircleRuleBasics

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P11
open LQGMetric.CircleAvg
open IGBlueprint.Lib IGBlueprint.Lib.N76_1Fin
open N76_1CircleIndex N76_1ZeroWidth N76_1CirclePatch

attribute [local irreducible] ChartGood rawRead curve pullAdd restrictField quantumCircle

/-- The actual `LQGMetric` mollifiers read every conformal image circle on the
single chart-good event. -/
theorem chart_circle_tendsto {U V : Window} {F : ℂ → ℂ} {b : ℂ → ℝ}
    {h : Fld U} (hh : ChartGood h) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U))
    (hb : ContinuousOn b (points V)) {g : PlaneField}
    (hg : restrictField V g = pullAdd V F b h) {z : ℂ} {r : ℝ}
    (hz : (z, r) ∈ circleDomain V) :
    Tendsto (fun n => mollAvg g n z r) atTop
      (𝓝 (rawRead h (curve F z r) + Real.circleAverage b z r)) := by
  obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hz
  obtain ⟨P, p1, p2, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule hF hi hm hb
  have ht := (localCircleBump_pushed_tendsto hh hF hi hm p1 p3 p4 hz.1 hrρ hρ).add
    (localCircleBump_continuous_average hb hz.1 hrρ hρ)
  apply ht.congr'
  filter_upwards [localCircleBump_eventually hz.1.le hrρ hρ] with n hn
  rw [mollAvg_eq, ← p2 h (localCircleBump V n z r), ← hg]
  exact Lib.N21_2Fin.restrict_eval (show V ≤ ⊤ from le_top) g
    (localCircleBump V n z r) (circBump n z r) hn.symm

theorem chart_circle_eq {U V : Window} {F : ℂ → ℂ} {b : ℂ → ℝ}
    {h : Fld U} (hh : ChartGood h) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U))
    (hb : ContinuousOn b (points V)) {g : PlaneField}
    (hg : restrictField V g = pullAdd V F b h) {z : ℂ} {r : ℝ}
    (hz : (z, r) ∈ circleDomain V) :
    LQGMetric.circleAvg g r z = quantumCircle (restrictField V g) z r := by
  rw [circleAvg_eq_of_tendsto (chart_circle_tendsto hh hF hi hm hb hg hz), hg,
    (raw_pull hh hF hi hm hb).quantum hz]

theorem chart_circle_continuous {U V : Window} {F : ℂ → ℂ} {b : ℂ → ℝ}
    {h : Fld U} (hh : ChartGood h) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U))
    (hb : ContinuousOn b (points V)) {g : PlaneField}
    (hg : restrictField V g = pullAdd V F b h) {K : Set ℂ}
    (hK : IsCompact K) (hKV : K ⊆ points V) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (LQGMetric.circleAvg g ε) K := by
  obtain ⟨δ, hδ, hc, hd⟩ := (raw_pull hh hF hi hm hb).patch (Subset.refl _) K hKV hK
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hco : ContinuousOn (fun z => quantumCircle (pullAdd V F b h) z ε) K :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hz, hε⟩)
  apply hco.congr
  intro z hz
  rw [chart_circle_eq hh hF hi hm hb hg ⟨hε.1, (hd z hz ε hε).1⟩, hg]

end CriticalFK.P11
