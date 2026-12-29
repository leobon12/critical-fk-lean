import CriticalFK.P801Defs
import IGBlueprint.Lib.N37_4FinTipHar
import IGBlueprint.Lib.N25_1Positive
import Mathlib.Probability.Kernel.CondDistrib

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1073
open LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one exists_seq_test tendsto_cov)

/-- Finite retained measures admit one kernel with all distributional characters. -/
theorem kernel_chars {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Window} (hU : ZBAdmissible U)
    {h : Ω → Fld U} {r : Ω → X} {g : X → Fld U} {A : X → Window}
    (hh : Measurable h) (hr : Measurable r) (hg : Measurable g) (ha : Measurable A)
    (hA : ∀ᵐ x ∂P.map r, A x ≤ U)
    (hc : ∀ B, MeasurableSet B → ∀ φ : Test U,
      (∫ ω in r ⁻¹' B, cis (h ω φ) ∂P) =
        ∫ ω in r ⁻¹' B, charGaussian (g (r ω) φ) (greenCov (points (A (r ω))) φ φ) ∂P) :
    ∃ K : Kernel X (Fld U), IsMarkovKernel K ∧
      P.map (fun ω => (r ω, h ω)) = (P.map r) ⊗ₘ K ∧
      ∀ᵐ x ∂P.map r, Gau (A x) (K x) id (g x) := by
  letI : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  let K := condDistrib h r P
  have hj : P.map (fun ω => (r ω, h ω)) = (P.map r) ⊗ₘ K :=
    (compProd_map_condDistrib hr.aemeasurable hh.aemeasurable).symm
  refine ⟨K, inferInstance, hj, ?_⟩
  have mc (φ : Test U) : Measurable fun T : Fld U => cis (T φ) :=
    cis_cont.measurable.comp (measurable_distOn_apply φ)
  have msm (φ : Test U) : StronglyMeasurable fun x => ∫ T, cis (T φ) ∂K x :=
    ((mc φ).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have key (φ : Test U) : ∀ᵐ x ∂P.map r, (∫ T, cis (T φ) ∂K x) =
      charGaussian (g x φ) (greenCov (points (A x)) φ φ) := by
    have hAU : ∀ᵐ W ∂(P.map r).map A, W ≤ U :=
      (ae_map_iff ha.aemeasurable (N25_1.measurableSet_le_window U)).2 hA
    have hv := (N25_1.aemeasurable_greenCov_window hAU φ).comp_measurable ha
    have hm := (measurable_distOn_apply φ).comp hg
    have hcm : AEMeasurable (fun x => charGaussian (g x φ)
        (greenCov (points (A x)) φ φ)) (P.map r) := by
      have hcont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
        unfold charGaussian
        fun_prop
      exact hcont.measurable.comp_aemeasurable (hm.aemeasurable.prodMk hv)
    have i1 : Integrable (fun x => ∫ T, cis (T φ) ∂K x) (P.map r) :=
      Integrable.of_bound (msm φ).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun T => (norm_cis_one _).le)).trans ?_
        simp)
    have i2 : Integrable (fun x => charGaussian (g x φ)
        (greenCov (points (A x)) φ φ)) (P.map r) := by
      apply Integrable.of_bound hcm.aestronglyMeasurable 1
      filter_upwards [hA] with x hx
      exact P201.norm_charG (N26_1Fin.greenCov_nonneg hU hx φ)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ i1 i2 fun B hB _ => ?_
    rw [setIntegral_map hB hcm.aestronglyMeasurable hr.aemeasurable, ← hc B hB φ]
    have he : (∫ ω in r ⁻¹' B, cis (h ω φ) ∂P) =
        ∫ z in B ×ˢ (univ : Set (Fld U)), cis (z.2 φ) ∂(P.map r) ⊗ₘ K := by
      rw [← hj, setIntegral_map (f := fun z : X × Fld U => cis (z.2 φ))
        (hB.prod MeasurableSet.univ) ((mc φ).comp measurable_snd).aestronglyMeasurable
        (hr.prodMk hh).aemeasurable]
      refine setIntegral_congr_set (Eventually.of_forall fun ω => propext ?_)
      simp
    rw [he, Measure.setIntegral_compProd (f := fun z : X × Fld U => cis (z.2 φ))
      hB MeasurableSet.univ (Integrable.of_bound ((mc φ).comp measurable_snd).aestronglyMeasurable
        1 (ae_of_all _ fun z => (norm_cis_one _).le)).integrableOn]
    simp only [Measure.restrict_univ]
  filter_upwards [ae_all_iff.2 fun j => key (distGen U j), hA] with x hx hax φ
  obtain ⟨j, hj⟩ := exists_seq_test φ
  have hv := tendsto_cov hU hax hj
  have hm := ((g x).continuous.tendsto φ).comp hj
  have hcont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    unfold charGaussian
    fun_prop
  have hlim := (hcont.tendsto _).comp (hm.prodMk_nhds hv)
  have hi := tendsto_chars (μ := K x) hj 1
  simp only [one_mul] at hi
  exact tendsto_nhds_unique hi (hlim.congr fun n => (hx (j n)).symm)

end CriticalFK.P1073
