import MoT.GEN
import CriticalFK.P11Background
import CriticalFK.P11SampleFacts
import CriticalFK.P11MeasurableScalar
import CriticalFK.P11FiniteMarks
import CriticalFK.P11ProbabilityVersion
import CriticalFK.P11AreaShift
import CriticalFK.P11AreaTransport
import CriticalFK.P11PoleCircle
import CriticalFK.P11CircleProbability
import CriticalFK.ST2Named

/-! P266: the proof of P11 (`P11ST2Subcritical.lean`) that the subcritical setup holds, for the definitions of
`ST2Subcritical.lean` as they stand. It cannot be imported from there, since that file declares the same names again.
Once the filled copy is in the place of the original, this file is superfluous but still correct. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P266.Setup
open ST2 P11

theorem subcritical_parameters {γ : ℝ} (hγ : Subcritical γ) :
    γ ∈ Ioo 0 2 ∧ 0 < 4 - γ ^ 2 ∧ 4 - γ ^ 2 < 4 := by
  have hpos : 0 < γ := lt_trans (Real.sqrt_pos.2 (by norm_num)) hγ.1
  exact ⟨⟨hpos, hγ.2⟩, by nlinarith [hγ.2], by nlinarith⟩

theorem ordinary_probability {γ : ℝ} (hγ : Subcritical γ) :
    IsProbabilityMeasure (ordinarySphere γ) := by
  obtain ⟨h, hW, hW'⟩ := subcritical_parameters hγ
  exact (MoT.GEN.sphereAt_spec h hW hW' (by norm_num : (0 : ℝ) < 1)).1

theorem ordinary_area {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ h ∂ordinarySphere γ, originalArea γ h univ = 1 := by
  obtain ⟨h, hW, hW'⟩ := subcritical_parameters hγ
  filter_upwards [sphere_area_one h hW hW'] with f hf
  simpa only [originalArea, Measure.map_apply measurable_pt MeasurableSet.univ,
    preimage_univ] using hf

theorem ordinary_diffuse {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ h ∂ordinarySphere γ, ∀ x, originalArea γ h {x} = 0 := by
  filter_upwards [sphere_no_atoms (subcritical_parameters hγ).1 (4 - γ ^ 2) 1]
    with h hh
  exact map_pt_no_atoms hh

theorem ordinary_regular (γ : ℝ) :
    ∀ᵐ h ∂ordinarySphere γ, ∃ H : HMinusOne, localField (QGamma γ) H = h :=
  sphere_round_regular γ (4 - γ ^ 2) 1

theorem samples_probability {γ : ℝ} (hγ : Subcritical γ) :
    IsProbabilityMeasure (subcriticalSamples γ) := by
  have := ordinary_probability hγ
  exact sampling_probability γ (ordinary_area hγ)

theorem samples_distinct {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ, DistinctMarks s.2 :=
  sampling_distinct γ (ordinary_area hγ) (ordinary_diffuse hγ)

theorem samples_raw_property {γ : ℝ} (hγ : Subcritical γ)
    {R : PlaneField → Prop} (hR : ∀ᵐ h ∂ordinarySphere γ, R h) :
    ∀ᵐ s ∂subcriticalSamples γ, R s.1 := by
  have hm : (subcriticalSamples γ).map Prod.fst = ordinarySphere γ :=
    sampling_fst γ (ordinary_area hγ)
  apply ae_of_ae_map measurable_fst.aemeasurable
  rwa [hm]

theorem samples_coordinate {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ,
      FieldTransform (QGamma γ) (normalizingMap s.2) (hGamma γ s) s.1 := by
  filter_upwards [samples_distinct hγ, samples_raw_property hγ (ordinary_regular γ)]
    with s hs hr
  have h := recoordinate_spec (QGamma γ) (scalarize (QGamma γ) s.1)
    (normalizingMap s.2) (normalizingMap_spec hs).1
  rwa [scalarize_spec (QGamma γ) s.1 hr] at h

theorem samples_shifted_regular (γ : ℝ) (s : SubcriticalSample) :
    localField (QGamma γ) (HGamma γ s) = shiftedField γ s := by
  apply scalarize_spec
  exact localField_shift (QGamma γ)
    (recoordinate (QGamma γ) (scalarize (QGamma γ) s.1) (normalizingMap s.2)) (cGamma γ)

theorem hGamma_measurable {γ : ℝ} (hγ : Subcritical γ) :
    AEMeasurable (hGamma γ) (subcriticalSamples γ) := by
  have hr := aemeasurable_sample_recoordinate γ (samples_distinct hγ)
    (sampling_finite γ (ordinary_area hγ))
  exact (measurable_localField (MoT.Q γ)).comp_aemeasurable hr

theorem shiftedField_measurable {γ : ℝ} (hγ : Subcritical γ) :
    AEMeasurable (shiftedField γ) (subcriticalSamples γ) :=
  (MoT.S04C3.meas_shift measurable_id (measurable_const (a := cGamma γ))).comp_aemeasurable
    (hGamma_measurable hγ)

theorem HGamma_measurable {γ : ℝ} (hγ : Subcritical γ) :
    AEMeasurable (HGamma γ) (subcriticalSamples γ) :=
  (measurable_scalarize (QGamma γ)).comp_aemeasurable (shiftedField_measurable hγ)

theorem measurable_originalArea (γ : ℝ) : Measurable (originalArea γ) :=
  (Measure.measurable_map pt measurable_pt).comp (MoT.S04C3.meas_plane γ)

theorem measurable_scale_measure {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞) :
    Measurable (fun μ : Measure X => c • μ) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simpa only [Measure.smul_apply, smul_eq_mul] using (Measure.measurable_coe hE).const_mul c

theorem nuGamma_measurable {γ : ℝ} (hγ : Subcritical γ) :
    AEMeasurable (nuGamma γ) (subcriticalSamples γ) :=
  (measurable_scale_measure _).comp_aemeasurable
    ((measurable_originalArea γ).comp_aemeasurable (shiftedField_measurable hγ))

theorem state_measurable {γ : ℝ} (hγ : Subcritical γ) :
    AEMeasurable (subcriticalState γ) (subcriticalSamples γ) :=
  aemeasurable_state_pair (HGamma_measurable hγ) (nuGamma_measurable hγ)

theorem subcritical_exact_law {γ : ℝ} (hγ : Subcritical γ) :
    (subcriticalLaw γ : Measure State) =
      (subcriticalSamples γ).map (subcriticalState γ) := by
  have := samples_probability hγ
  have := (Measure.isProbabilityMeasure_map_iff (state_measurable hγ)).2 this
  exact probabilityVersion_eq _

theorem nuGamma_area {γ : ℝ} (hγ : Subcritical γ) (s : SubcriticalSample) :
    nuGamma γ s = originalArea γ (hGamma γ s) := by
  have hpos := (subcritical_parameters hγ).1.1
  have hc : 0 < 2 * (2 - γ) := by nlinarith [hγ.2]
  have he : Real.exp (γ * cGamma γ) = 2 * (2 - γ) := by
    unfold cGamma
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul, Real.exp_log hc]
  unfold nuGamma originalArea shiftedField
  rw [planeArea_shift, Measure.map_smul, he, smul_smul,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.2 hc)) ENNReal.ofReal_ne_top, one_smul]
  exact measurable_pt.aemeasurable

theorem sample_area_transport {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ, originalArea γ (hGamma γ s) =
      (originalArea γ s.1).map (normalizingMap s.2).symm := by
  filter_upwards [samples_coordinate hγ, samples_distinct hγ,
    sampling_finite γ (ordinary_area hγ),
    samples_raw_property hγ (sphere_two_area_charts (subcritical_parameters hγ).1 1)]
    with s hc hd hf ha
  obtain ⟨hh, k, hk, hn, hI⟩ := ha
  have hm := normalizingMap_finite hd hf
  unfold hGamma at hc
  unfold originalArea hGamma
  rw [hm] at hc ⊢
  exact pole_area_transport hc hh hk hn hI

theorem samples_measure_identity {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ,
      nuGamma γ s = originalArea γ (hGamma γ s) ∧
      nuGamma γ s = (originalArea γ s.1).map (normalizingMap s.2).symm := by
  filter_upwards [sample_area_transport hγ] with s hs
  exact ⟨nuGamma_area hγ s, (nuGamma_area hγ s).trans hs⟩

theorem samples_area_probability {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ, IsProbabilityMeasure (nuGamma γ s) := by
  filter_upwards [samples_measure_identity hγ,
    samples_raw_property hγ (ordinary_area hγ)] with s hm ha
  have : IsProbabilityMeasure (originalArea γ s.1) := ⟨ha⟩
  rw [hm.2]
  exact (Measure.isProbabilityMeasure_map_iff
    (normalizingMap s.2).symm.continuous.measurable.aemeasurable).2 this

theorem subcritical_exact_area {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ,
      ((subcriticalState γ s).2 : Measure Sphere) = nuGamma γ s := by
  filter_upwards [samples_area_probability hγ] with s hs
  have := hs
  exact probabilityVersion_eq _

/-- The sampled Mobius chart has circle-area convergence on the whole plane. -/
theorem samples_circle_area {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ s ∂subcriticalSamples γ,
      vagueLocal univ (circleMeasure γ (hGamma γ s)) (MoT.planeArea γ (hGamma γ s)) := by
  filter_upwards [samples_coordinate hγ, samples_distinct hγ,
    sampling_finite γ (ordinary_area hγ),
    samples_raw_property hγ (sphere_two_circle_charts (subcritical_parameters hγ).1 1)]
    with s hT hd hf ha
  obtain ⟨hhc, hha, k, hkc, hka, hn, hI⟩ := ha
  have hm := normalizingMap_finite hd hf
  unfold hGamma at hT ⊢
  rw [hm] at hT ⊢
  exact pole_circle_area hT hhc hha hkc hka hn hI

theorem samples_circle_convention {γ : ℝ} (hγ : Subcritical γ) : CircleAreaConvention γ := by
  intro φ hφ
  have := samples_probability hγ
  apply circle_inMeasure_of_ae (fun ε =>
    ((measurable_circle_integral γ ε φ).comp_aemeasurable (hGamma_measurable hγ)).aestronglyMeasurable)
  filter_upwards [samples_circle_area hγ] with s hs
  apply (hs.2.2 φ φ.continuous hφ.1 (subset_univ _)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [circleMeasure_integral γ (hGamma γ s) (show 0 ≤ ε from le_of_lt hε)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change (ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg (hGamma γ s) ε z)) * φ z =
    φ z * (ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg (hGamma γ s) ε z))
  ring

theorem setup_all : ST2.SubcriticalSetupAll := by
  intro γ hγ
  exact
    { raw_probability := ordinary_probability hγ
      raw_area_one := ordinary_area hγ
      raw_no_atoms := ordinary_diffuse hγ
      raw_regular := ordinary_regular γ
      mark_kernel_measurable := marks_kernel_measurable γ
      sampling_probability := samples_probability hγ
      fresh_marks_distinct := samples_distinct hγ
      coordinate := samples_coordinate hγ
      shifted_regular := ae_of_all _ (samples_shifted_regular γ)
      measure_identity := samples_measure_identity hγ
      area_probability := samples_area_probability hγ
      state_measurable := state_measurable hγ
      exact_area := subcritical_exact_area hγ
      exact_law := subcritical_exact_law hγ
      circle_convention := samples_circle_convention hγ }

#print axioms setup_all
end CriticalFK.P266.Setup
