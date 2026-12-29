import CriticalFK.P1169Defs

/-! P1169: the field given a screen has the prescribed Gaussian law; an almost
sure property of every fixed geometry then holds on the original sample space
as soon as it is null measurable. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1169
open S10 P202

/-- An almost sure property in almost every fibre, for null-measurable sets. -/
theorem ae_compProd_of_null {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {κ : Kernel X Y} [IsSFiniteKernel κ] {P : X × Y → Prop}
    (hm : NullMeasurableSet {q | P q} (μ ⊗ₘ κ))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, P (x, y)) : ∀ᵐ q ∂μ ⊗ₘ κ, P q := by
  obtain ⟨N, hN, hNm, hNe⟩ := hm.compl.exists_measurable_subset_ae_eq
  have h1 : (μ ⊗ₘ κ) N = 0 := by
    rw [Measure.compProd_apply hNm, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hNm)]
    filter_upwards [h] with x hx
    exact measure_mono_null (fun y hy => hN hy) (ae_iff.1 hx)
  rw [ae_iff]
  exact (measure_congr hNe).symm.trans h1

theorem tame_mean {U : Window} {A : Layer} (hA : Tame U A) :
    ∃ C : ℝ, ∀ z, |layerMean U A z| ≤ C := by
  obtain ⟨-, -, C, hC⟩ := hA
  refine ⟨|C|, fun z => ?_⟩
  by_cases h : ∃ n, z ∈ points (cell U A n)
  · obtain ⟨n, hn⟩ := h
    rw [layerMean_of_mem hn]
    exact (hC n (index_of_mem hn)).trans (le_abs_self C)
  · rw [layerMean_of_notMem (not_exists.1 h), abs_zero]
    exact abs_nonneg C

theorem tame_locInt {U : Window} {A : Layer} (hA : Tame U A) (s : Set ℂ) :
    LocallyIntegrableOn (layerMean U A) s := by
  obtain ⟨C, hC⟩ := tame_mean hA
  refine LocallyIntegrable.locallyIntegrableOn ?_ s
  refine (locallyIntegrable_const C).mono (measurable_layerMean_z U A).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hC z).trans (le_abs_self _)

/-- The joint law of the field and a screen. -/
def joint (U : Window) (c : ℝ) (B : Fld U → Layer) : Measure (Fld U × Layer) :=
  (gffLaw U (fun _ => c)).map fun h => (h, B h)

variable {U : Window} {c : ℝ} {B : Fld U → Layer}

theorem joint_probability (hU : ZBAdmissible U) (hB : Screen U c B) :
    IsProbabilityMeasure (joint U c B) := by
  let := isProbability_gff hU c
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hB.meas).aemeasurable).2
    inferInstance

theorem joint_snd (hB : Screen U c B) :
    (joint U c B).map Prod.snd = (gffLaw U (fun _ => c)).map B := by
  have hpm : Measurable fun h : Fld U => (h, B h) := measurable_id.prodMk hB.meas
  rw [joint, Measure.map_map measurable_snd hpm]
  rfl

theorem compProd_eq (hU : ZBAdmissible U) (hB : Screen U c B) :
    haveI := joint_probability hU hB
    ((joint U c B).map Prod.snd) ⊗ₘ fibre U (joint U c B) =
      (gffLaw U (fun _ => c)).map fun h => (B h, h) := by
  have := joint_probability hU hB
  have hpm : Measurable fun h : Fld U => (h, B h) := measurable_id.prodMk hB.meas
  rw [fibre_joint, joint, Measure.map_map measurable_swap hpm]
  rfl

theorem fibre_one (hU : ZBAdmissible U) (hB : Screen U c B) (φ : Test U) :
    haveI := joint_probability hU hB
    ∀ᵐ A ∂(joint U c B).map Prod.snd, ∫ T, cis (T φ) ∂fibre U (joint U c B) A =
      charGaussian (∫ z, layerMean U A z * φ z) (greenCov (points U \ A.trace) φ φ) := by
  have hPr := joint_probability hU hB
  set P := joint U c B with hP
  have hqm : Measurable fun h : Fld U => (B h, h) := hB.meas.prodMk measurable_id
  have hcm : Measurable fun T : Fld U => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  have : IsProbabilityMeasure (P.map (Prod.snd : Fld U × Layer → Layer)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let G : Layer → ℂ := fun A => charGaussian (∫ z, layerMean U A z * φ z)
    (greenCov (points U \ A.trace) φ φ)
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hG : AEStronglyMeasurable G (P.map Prod.snd) :=
    (hcc.measurable.comp_aemeasurable ((measurable_mean φ).aemeasurable.prodMk
      (aemeasurable_off _ φ))).aestronglyMeasurable
  have hGi : Integrable G (P.map Prod.snd) := Integrable.of_bound hG 1 (ae_of_all _ fun A =>
    norm_charGaussian_le _ (Lib.N22_1Fin.greenCov_nonneg hU A.closed.isClosed φ))
  let f : Layer → ℂ := fun A => ∫ T, cis (T φ) ∂fibre U P A
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := Layer))).stronglyMeasurable.integral_kernel_prod_right'
      (κ := fibre U P)
  have hfi : Integrable f (P.map Prod.snd) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun A => by
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun S hS _ => ?_
  have hi : Integrable (fun x : Layer × Fld U => cis (x.2 φ)) ((P.map Prod.snd) ⊗ₘ fibre U P) :=
    Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  have h1 : ∫ A in S, f A ∂P.map Prod.snd =
      ∫ x in S ×ˢ univ, cis (x.2 φ) ∂((P.map Prod.snd) ⊗ₘ fibre U P) := by
    rw [Measure.setIntegral_compProd hS MeasurableSet.univ hi.integrableOn]
    simp only [Measure.restrict_univ]
    rfl
  have h2 : ∫ x in S ×ˢ univ, cis (x.2 φ) ∂((P.map Prod.snd) ⊗ₘ fibre U P) =
      ∫ h in B ⁻¹' S, cis (h φ) ∂gffLaw U (fun _ => c) := by
    rw [compProd_eq hU hB, setIntegral_map (f := fun x : Layer × Fld U => cis (x.2 φ))
      (hS.prod MeasurableSet.univ) (hcm.comp measurable_snd).aestronglyMeasurable
      hqm.aemeasurable]
    refine setIntegral_congr_set (Eventually.of_forall fun x => propext ?_)
    show (B x, x) ∈ S ×ˢ univ ↔ B x ∈ S
    simp
  have h3 : ∫ A in S, G A ∂P.map Prod.snd =
      ∫ h in B ⁻¹' S, G (B h) ∂gffLaw U (fun _ => c) := by
    rw [hP, joint_snd hB] at hG ⊢
    exact setIntegral_map hS hG hB.meas.aemeasurable
  rw [h1, h2, h3]
  exact hB.char S hS φ

end CriticalFK.P1169
