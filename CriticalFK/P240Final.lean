import CriticalFK.P240Local
import CriticalFK.P11FiniteMarks
import CriticalFK.P11Background
import CriticalFK.P11MeasurableScalar
import CriticalFK.P11CircleProbability
import CriticalFK.ST4Final

/-! Page 3, area convention of the subcritical spheres: the approximants at a fixed radius are genuine
integrals, and their tested values are measurable. No hypothesis is used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P240
open IGBlueprint ST2

theorem parameters {γ : ℝ} (hγ : Subcritical γ) : γ ∈ Ioo 0 2 ∧ 0 < 4 - γ ^ 2 ∧ 4 - γ ^ 2 < 4 := by
  have hpos : 0 < γ := lt_trans (Real.sqrt_pos.2 (by norm_num)) hγ.1
  exact ⟨⟨hpos, hγ.2⟩, by nlinarith [hγ.2], by nlinarith⟩

theorem raw_probability {γ : ℝ} (hγ : Subcritical γ) : IsProbabilityMeasure (ordinarySphere γ) := by
  obtain ⟨h, hW, hW'⟩ := parameters hγ
  exact (MoT.GEN.sphereAt_spec h hW hW' (by norm_num : (0 : ℝ) < 1)).1

theorem raw_area {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ h ∂ordinarySphere γ, originalArea γ h univ = 1 := by
  obtain ⟨h, hW, hW'⟩ := parameters hγ
  filter_upwards [P11.sphere_area_one h hW hW'] with f hf
  simpa only [originalArea, Measure.map_apply P11.measurable_pt MeasurableSet.univ, preimage_univ] using hf

theorem raw_diffuse {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ h ∂ordinarySphere γ, ∀ x, originalArea γ h {x} = 0 := by
  filter_upwards [P11.sphere_no_atoms (parameters hγ).1 (4 - γ ^ 2) 1] with h hh
  exact P11.map_pt_no_atoms hh

theorem samples_distinct {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ, DistinctMarks s.2 :=
  P11.sampling_distinct γ (raw_area hγ) (raw_diffuse hγ)

theorem samples_raw {γ : ℝ} (hγ : Subcritical γ) {R : PlaneField → Prop}
    (hR : ∀ᵐ h ∂ordinarySphere γ, R h) : ∀ᵐ s ∂subcriticalSamples γ, R s.1 := by
  have hm : (subcriticalSamples γ).map Prod.fst = ordinarySphere γ :=
    P11.sampling_fst γ (raw_area hγ)
  apply ae_of_ae_map measurable_fst.aemeasurable
  rwa [hm]

theorem samples_coordinate {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ,
      FieldTransform (QGamma γ) (normalizingMap s.2) (hGamma γ s) s.1 := by
  filter_upwards [samples_distinct hγ, samples_raw hγ (P11.sphere_round_regular γ (4 - γ ^ 2) 1)]
    with s hs hr
  have h := recoordinate_spec (QGamma γ) (scalarize (QGamma γ) s.1)
    (normalizingMap s.2) (normalizingMap_spec hs).1
  rwa [scalarize_spec (QGamma γ) s.1 hr] at h

theorem hGamma_measurable {γ : ℝ} (hγ : Subcritical γ) :
    AEMeasurable (hGamma γ) (subcriticalSamples γ) := by
  have hr := P11.aemeasurable_sample_recoordinate γ (samples_distinct hγ)
    (P11.sampling_finite γ (raw_area hγ))
  exact (P11.measurable_localField (MoT.Q γ)).comp_aemeasurable hr

/-- A density with locally bounded circle averages is locally integrable. -/
theorem density_locallyIntegrable (γ : ℝ) {h : PlaneField} {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ z₀ : ℂ, ∃ δ > 0, ∃ M : ℝ, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball z₀ δ →
      |LQGMetric.circleAvg h ε z| ≤ M) :
    LocallyIntegrable (fun z : ℂ => subcriticalDensity γ h ε z) := by
  have hm : Measurable (fun z : ℂ => subcriticalDensity γ h ε z) := by
    unfold subcriticalDensity
    exact (((LQGMetric.measurable_circleAvg.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).const_mul γ).exp).const_mul _
  intro z₀
  obtain ⟨δ, hδ, M, hM⟩ := hb z₀
  refine ⟨ball z₀ δ, ball_mem_nhds z₀ hδ, ?_⟩
  refine Measure.integrableOn_of_bounded (M := ε ^ (γ ^ 2 / 2) * Real.exp (|γ| * M))
    measure_ball_lt_top.ne hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (hM.mono fun z hz hzb => ?_)
  unfold subcriticalDensity
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz hzb) (abs_nonneg γ)

/-- On one event the density at a fixed radius is locally integrable on the whole plane, also at the marks. -/
theorem samples_density {γ : ℝ} (hγ : Subcritical γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂subcriticalSamples γ,
      LocallyIntegrable (fun z : ℂ => subcriticalDensity γ (hGamma γ s) ε z) := by
  filter_upwards [samples_distinct hγ, samples_coordinate hγ,
    samples_raw hγ (sphere_good_ae γ (4 - γ ^ 2) 1)] with s hd hT hg
  exact density_locallyIntegrable γ hε
    fun z₀ => local_bound hg (normalizingMap_spec hd).1 hT hε z₀

theorem SubcriticalApproximationValidity_of : ST4.SubcriticalApproximationValidity := by
  intro γ hγ φ hφ
  refine ⟨fun ε _ => (P11.measurable_circle_integral γ ε φ).comp_aemeasurable
    (hGamma_measurable hγ), fun ε hε => ?_⟩
  filter_upwards [samples_density hγ hε] with s hs
  simpa only [smul_eq_mul] using
    hs.integrable_smul_left_of_hasCompactSupport φ.continuous hφ.1

end CriticalFK.P240
