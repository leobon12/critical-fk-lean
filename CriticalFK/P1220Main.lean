import CriticalFK.P1092Plan

/-! Exact marginals after simultaneous interior resampling (P1092.Gap1). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1220
open S10 P801 P1022 P203 P1092 Lib.N25_2 Lib.N22_1 Lib.N21_2 InteractingSLE.GFF LQGMetric

theorem measurable_add_pair {U : Window} :
    Measurable fun p : Fld U × Fld U => p.1 + p.2 :=
  measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp measurable_fst).add
      ((measurable_distOn_apply φ).comp measurable_snd)

/-- Characteristic functional of a zero-extended Gaussian field. -/
theorem ext_char {U A : Window} {ν : Measure (Fld U)} [IsProbabilityMeasure ν]
    (hZ : IsZBGFFExtOn A U id ν) (φ : Test U) :
    (∫ T, cis (T φ) ∂ν) =
      ((Real.exp (-(1 / 2) * greenCov (points A) φ φ) : ℝ) : ℂ) := by
  have hφ := hZ.gaussian.hasGaussianLaw_eval φ
  have hi := integral_exp_I_mul_of_hasGaussianLaw hφ (hZ.centered φ)
  rw [← covariance_self hφ.aemeasurable, hZ.covariance_eq'] at hi
  have he : (fun T : Fld U => cis (T φ)) =
      fun T => Complex.exp (Complex.I * (T φ : ℂ)) := by
    funext T; unfold cis; rw [mul_comm]
  rw [he]
  exact hi

/-- The common noise restricts to the noise of the smaller ambient disk. -/
theorem freshNoise_restrict {n R M : ℕ} (hR : n + 1 ≤ R) (hRM : R ≤ M) :
    (freshNoise n M (hR.trans hRM)).map (restrictField (fieldBall R)) =
      freshNoise n R hR := by
  have := freshNoise_probability n M (hR.trans hRM)
  have := freshNoise_probability n R hR
  have hm := measurable_restrictField (fieldBall_mono hRM)
  apply fld_measure_eq_of_char
  intro φ
  have hf : AEStronglyMeasurable (fun T : Fld (fieldBall R) => cis (T φ))
      ((freshNoise n M (hR.trans hRM)).map (restrictField (fieldBall R))) :=
    (continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable
  rw [integral_map hm.aemeasurable hf, ext_char (freshNoise_isZBGFFExtOn n R hR) φ]
  have h := ext_char (freshNoise_isZBGFFExtOn n M (hR.trans hRM))
    (testIncl (fieldBall R) (fieldBall M) φ)
  rw [coe_testIncl (fieldBall_mono hRM)] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  exact congrArg cis (congrArg (fun S : Fld (fieldBall R) => S φ)
    (Lib.N25_2.restrictField_eq (fieldBall_mono hRM) T))

/-- One-field resampling: erase the interior part, add an independent copy. -/
theorem resample_one (c : ℝ) {n R : ℕ} (hR : n + 1 ≤ R) :
    ((gffLaw (fieldBall R) (fun _ => c)).prod (freshNoise n R hR)).map
      (fun x => erasedField c n R hR x.1 + x.2) = gffLaw (fieldBall R) (fun _ => c) := by
  have hc : LocallyIntegrableOn (fun _ : ℂ => c) (points (fieldBall R)) :=
    (locallyIntegrable_const c).locallyIntegrableOn _
  have := freshNoise_probability n R hR
  set μ := gffLaw (fieldBall R) (fun _ => c) with hμ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gffLaw (fieldBall_admissible R) hc
  set r := regular (fieldBall R) (fun _ => c) with hr
  have hz : IsZeroBoundaryGFF (fieldBall R) (fun T => T - r) μ :=
    isZeroBoundaryGFF_gffLaw (fieldBall_admissible R) hc
  have hd := interiorProjection_markov hR hz
  have hsub : Measurable fun T : Fld (fieldBall R) => T - r := measurable_sub_fld r
  have hG := measurable_interiorProjection n R hR
  have hN : μ.map (fun T => interiorProjection n R hR (T - r)) = freshNoise n R hR := by
    unfold freshNoise
    rw [← map_eq_gffLaw_zero (fieldBall_admissible R) hz, Measure.map_map hG hsub]
    rfl
  have he : Measurable fun T : Fld (fieldBall R) =>
      (T - r) - interiorProjection n R hR (T - r) :=
    measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp hsub).sub
      ((measurable_distOn_apply φ).comp (hG.comp hsub))
  have hp := congrArg (Measure.map fun q : Fld (fieldBall R) × Fld (fieldBall R) => q.2 + r)
    (hd.map_pair_eq hsub)
  have hadd : Measurable fun p : Fld (fieldBall R) × Fld (fieldBall R) => (p.1, p.1 + p.2) :=
    measurable_fst.prodMk measurable_add_pair
  have hlast : Measurable fun q : Fld (fieldBall R) × Fld (fieldBall R) => q.2 + r :=
    (measurable_add_fld r).comp measurable_snd
  rw [hN, Measure.map_map hlast (he.prodMk hsub), Measure.map_map hlast hadd] at hp
  have hprod := Measure.map_prod_map μ (freshNoise n R hR) he measurable_id
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map (hlast.comp hadd) (he.prodMap measurable_id)] at hp
  have h1 : ((fun q : Fld (fieldBall R) × Fld (fieldBall R) => q.2 + r) ∘
      fun T => ((T - r) - interiorProjection n R hR (T - r), T - r)) = id := by
    funext T; simp
  rw [h1, Measure.map_id] at hp
  refine Eq.trans ?_ hp.symm
  congr 1
  funext x
  simp only [erasedField, Function.comp, Prod.map, id, ← hr]
  abel

/-- Resampling with noise from a larger ambient disk. -/
theorem resample_ambient {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) {n R M : ℕ} (hR : n + 1 ≤ R) (hRM : R ≤ M)
    {X : Ω → Fld (fieldBall R)} (hX : Measurable X)
    (hlaw : P.map X = gffLaw (fieldBall R) (fun _ => c)) :
    (P.prod (freshNoise n M (hR.trans hRM))).map
      (fun x => erasedField c n R hR (X x.1) + restrictField (fieldBall R) x.2) =
      gffLaw (fieldBall R) (fun _ => c) := by
  have := freshNoise_probability n M (hR.trans hRM)
  have hm := measurable_restrictField (fieldBall_mono hRM)
  have hf : Measurable fun x : Fld (fieldBall R) × Fld (fieldBall R) =>
      erasedField c n R hR x.1 + x.2 :=
    measurable_add_pair.comp ((measurable_erasedField c n R hR).prodMap measurable_id)
  have h := Measure.map_prod_map P (freshNoise n M (hR.trans hRM)) hX hm
  rw [hlaw, freshNoise_restrict hR hRM] at h
  rw [← resample_one c hR, h, Measure.map_map hf (hX.prodMap hm)]
  rfl

theorem Gap1_of : CriticalFK.P1092.Gap1 := by
  intro p e f n R T hR hT P hp
  have := hp.1
  have hm := measurable_resampleReadout p e f n R T hR hT
  refine ⟨resampledLaw_probability p e f n R T hR hT P, ?_, ?_⟩
  · unfold resampledLaw
    rw [Measure.map_map measurable_fst hm]
    exact resample_ambient _ hR (le_max_left R T) measurable_fst hp.2.1
  · unfold resampledLaw
    rw [Measure.map_map measurable_snd hm]
    exact resample_ambient _ hT (le_max_right R T) measurable_snd hp.2.2

#print axioms Gap1_of
end CriticalFK.P1220
