import CriticalFK.P515Chart
import CriticalFK.ST3Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! P515: the great-circle metric (used by the statements of I01) and the chordal metric (used by
P30) have the same one-dimensional Hausdorff measure; the chart for the great-circle metric. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P515
open CriticalFK.S15 CriticalFK.P30

theorem arcsin_small {K : ℝ} (hK : 1 < K) :
    ∃ r > (0 : ℝ), ∀ s, 0 ≤ s → s < r → Real.arcsin s ≤ K * s := by
  have h : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have h1 := h.isLittleO.def (sub_pos.2 hK)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨r, hr, fun s h0 hs => ?_⟩
  have h3 := h2 s (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact hs)
  simp only [Real.arcsin_zero, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs,
    abs_of_nonneg h0] at h3
  linarith [le_abs_self (Real.arcsin s - s)]

/-- Arclength for the great-circle metric is arclength for the chordal metric. -/
theorem hausdorff_metric :
    @Measure.hausdorffMeasure ST2.Sphere
      (@MetricSpace.toEMetricSpace _ ST3.sphereMetric) _ _ 1 =
    @Measure.hausdorffMeasure ST2.Sphere
      (@MetricSpace.toEMetricSpace _ IGBlueprint.Lib.CurveBorel.sphMetric) _ _ 1 := by
  have hc := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have hL : @LocSim ST2.Sphere ST2.Sphere IGBlueprint.Lib.CurveBorel.sphMetric ST3.sphereMetric
      id univ (fun _ => 1) := by
    intro x _
    refine ⟨one_pos, fun K hK => ?_⟩
    have hK' : (1 : ℝ) < K := by exact_mod_cast hK
    obtain ⟨r, hr, h⟩ := arcsin_small hK'
    refine ⟨r, hr, fun a ha b hb => ?_, fun a _ => ⟨by simpa using hK.le, by simpa using hK.le⟩⟩
    let := IGBlueprint.Lib.CurveBorel.sphMetric
    have e1 : dist a b = 2 * IGBlueprint.Lib.CurveBorel.sarg a b :=
      IGBlueprint.Lib.CurveBorel.sph_dist a b
    have s0 := IGBlueprint.Lib.CurveBorel.sarg_nonneg a b
    have d : dist a b < 2 * r := by
      have h1 : dist a x < r := ha.1
      have h2 : dist b x < r := hb.1
      linarith [dist_triangle_right a b x]
    have h3 := h _ s0 (by linarith)
    have h4 : dist a b ≤ sdist a b := IGBlueprint.Lib.CurveBorel.dist_le_sdist a b
    have h5 : sdist a b = 2 * Real.arcsin (IGBlueprint.Lib.CurveBorel.sarg a b) :=
      IGBlueprint.Lib.CurveBorel.sdist_eq a b
    have h6 : (0 : ℝ) ≤ dist a b := dist_nonneg
    constructor
    · change sdist a b ≤ K * ((1 : ℝ≥0) : ℝ) * dist a b
      rw [NNReal.coe_one, h5, e1]; linarith
    · change ((1 : ℝ≥0) : ℝ) * dist a b ≤ K * sdist a b
      rw [NNReal.coe_one, one_mul]; nlinarith
  ext E hE
  have := @hausdorff_image_eq ST2.Sphere ST2.Sphere IGBlueprint.Lib.CurveBorel.sphMetric _ _
    ST3.sphereMetric _ _ hc id univ (fun _ => 1) (injOn_id _)
    (fun E _ hE => by rwa [image_id]) hL E hE (subset_univ _)
  rw [image_id] at this
  rw [this]
  simp

/-- The chart of `P515Chart`, for the great-circle metric. -/
def chartG (p : ℂ) :
    ConfChart (volume : Measure ℂ) roundArea univ ({pt p}ᶜ : Set ST2.Sphere) where
  g := fwd p
  h := bwd p
  lam := fun u => ENNReal.ofReal (lam p u)
  hg := (continuous_fwd p).measurable
  hh := measurable_bwd p
  hlam := (continuous_lam p).measurable.ennreal_ofReal
  hS := MeasurableSet.univ
  hT := isClosed_singleton.measurableSet.compl
  gmem := fun u _ => fwd_ne p u
  hmem := fun _ _ => mem_univ _
  hgx := fun u _ => bwd_fwd p u
  ghy := fun _ hy => fwd_bwd hy
  pos := fun u _ => by simpa using lam_pos p u
  fin := fun _ _ => ENNReal.ofReal_ne_top
  len := fun F hF => by
    rw [hausdorff_metric]
    exact @ConfChart.len ℂ ST2.Sphere _ _ _ IGBlueprint.Lib.CurveBorel.sphMetric _ _ _ _ _ _ (chart p) F hF
  area := @ConfChart.area ℂ ST2.Sphere _ _ _ IGBlueprint.Lib.CurveBorel.sphMetric _ _ _ _ _ _
    (chart p)

end CriticalFK.P515
