import CriticalFK.P1073Outline
import CriticalFK.P1073Kernels
import CriticalFK.P1073Harmonic

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1073
open P801 LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin

/-- The full character kernel on the success event has a harmonic mean. -/
theorem kernelHarmonic : KernelHarmonic := by
  intro Ω 𝒜 mΩ P _ U hU c h g A E hlaw hrec
  have hu : ZBAdmissible U := P201.adm hU.2
  have he : MeasurableSet E := hrec.le _ hrec.success
  let X := ULift Ω
  letI : MeasurableSpace X := 𝒜.comap ULift.down
  let r : Ω → X := ULift.up
  have hd : @Measurable X Ω _ 𝒜 ULift.down := comap_measurable _
  have hrA : @Measurable Ω X 𝒜 _ r := measurable_comap_iff.2 measurable_id
  have hr : Measurable r := hrA.mono hrec.le le_rfl
  let μ : Measure X := (P.restrict E).map r
  have hA : ∀ᵐ x ∂μ, A x.down ≤ U := by
    exact (ae_map_iff hr.aemeasurable
      ((hrec.om.comp hd) (N25_1.measurableSet_le_window U))).2
        ((ae_restrict_iff' he).2 hrec.sub)
  have hcond : ∀ B, MeasurableSet B → ∀ φ : Test U,
      (∫ ω in r ⁻¹' B, cis (h ω φ) ∂P.restrict E) =
        ∫ ω in r ⁻¹' B, charGaussian (g (r ω).down φ)
          (greenCov (points (A (r ω).down)) φ φ) ∂P.restrict E := by
    intro B hB φ
    simp only [Measure.restrict_restrict (hr hB)]
    exact hrec.cond (r ⁻¹' B ∩ E) ((hrA hB).inter hrec.success) inter_subset_right φ
  obtain ⟨K, hK, hj, hG⟩ :=
    kernel_chars hu hrec.hm hr (hrec.gm.comp hd) (hrec.om.comp hd) hA hcond
  letI := hK
  have hL : ∀ φ : Test U,
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (y φ)) ∂K x ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (h ω φ)) ∂P := by
    intro φ
    have hf : Measurable fun y : Fld U => ENNReal.ofReal (Real.exp (y φ)) :=
      (Real.measurable_exp.comp (measurable_distOn_apply φ)).ennreal_ofReal
    calc
      _ = ∫⁻ z : X × Fld U, ENNReal.ofReal (Real.exp (z.2 φ)) ∂μ ⊗ₘ K :=
        (Measure.lintegral_compProd (hf.comp measurable_snd)).symm
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (h ω φ)) ∂P.restrict E := by
        rw [← hj]
        exact lintegral_map (hf.comp measurable_snd) (hr.prodMk hrec.hm)
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have hm : LocallyIntegrableOn (fun _ : ℂ => c) (points U) :=
    continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet
  have hc : Gau U P h (regular U (fun _ => c)) := by
    intro φ
    have hf := N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
    calc
      _ = ∫ y : Fld U, cis (y φ) ∂gffLaw U (fun _ => c) := by
        rw [← hlaw]
        exact (integral_map hrec.hm.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by
        simpa only [id_eq, N25_2.regular_apply hm] using
          N26_1Fin.gff_char hu (N25_2.gff_gffLaw hu hm) φ
  have hM : HarmonicDist (regular U (fun _ => c)) (points U) := by
    refine ⟨fun _ => c, ?_, fun φ _ => N25_2.regular_apply hm φ⟩
    exact fun z _ => InnerProductSpace.harmonicOnNhd_const c z (mem_univ z)
  have hh := harmonic_kernel hu hrec.hm hc hM hA hG hL
  exact (ae_restrict_iff' he).1 (ae_of_ae_map hr.aemeasurable hh)

/-- Harmonic recovery for the intersection record, retaining its success event. -/
theorem Gap3_of : CriticalFK.P1012.Gap3 := Gap3_outline kernelHarmonic

end CriticalFK.P1073
