import CriticalFK.P1169Law
import CriticalFK.P223Standard
import ThickPoints.HaZero

/-! P1169: the prescription holds in almost every fibre for all tests. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1169
open S10 P202

variable {U : Window} {c : ℝ} {B : Fld U → Layer}

/-- Continuity in the test: countably many tests are enough. -/
theorem prescribed_of_gen (hU : ZBAdmissible U) {Q : Measure (Fld U)} [IsProbabilityMeasure Q]
    {A : Layer} (hA : Tame U A)
    (h2 : ∀ j : ℕ × ℕ, ∫ T, cis (T (distGen U j)) ∂Q =
      charGaussian (∫ z, layerMean U A z * distGen U j z)
        (greenCov (points U \ A.trace) (distGen U j) (distGen U j))) : Prescribed Q A := by
  intro φ
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ
  let W : Window := ⟨points U \ A.trace, off_open U A⟩
  have hW : W ≤ U := fun w hw => hw.1
  have h5 := Lib.N27_1Fin.tendsto_cov (A := W) hU hW hj
  have hli := tame_locInt hA (points U)
  have h6 : Tendsto (fun i => ∫ z, layerMean U A z * distGen U (j i) z) atTop
      (𝓝 (∫ z, layerMean U A z * φ z)) := by
    simp only [← Lib.N25_2.regular_apply hli]
    exact ((regular U (layerMean U A)).continuous.tendsto φ).comp hj
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have h8 : Tendsto (fun i => ∫ T, cis (T (distGen U (j i))) ∂Q) atTop
      (𝓝 (∫ T, cis (T φ) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le)
      (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp ((T.continuous.tendsto φ).comp hj)
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h2 (j i)).symm)

/-- A null-measurable property which holds for every fixed tame layer and every
field with the prescribed law holds for the field and the screen. -/
theorem ae_screen (hU : ZBAdmissible U) (hB : Screen U c B) {G : Layer → Fld U → Prop}
    (hm : ∀ μ : Measure (Layer × Fld U), IsFiniteMeasure μ → (∀ᵐ q ∂μ, Tame U q.1) →
      NullMeasurableSet {q | G q.1 q.2} μ)
    (hG : ∀ A, Tame U A → ∀ Q : Measure (Fld U), IsProbabilityMeasure Q → Prescribed Q A →
      ∀ᵐ h ∂Q, G A h) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), G (B h) h := by
  have hPr := joint_probability hU hB
  have h1 : ∀ᵐ A ∂(joint U c B).map Prod.snd, ∀ j : ℕ × ℕ,
      ∫ T, cis (T (distGen U j)) ∂fibre U (joint U c B) A =
      charGaussian (∫ z, layerMean U A z * distGen U j z)
        (greenCov (points U \ A.trace) (distGen U j) (distGen U j)) :=
    ae_all_iff.2 fun j => fibre_one hU hB _
  have e : ((joint U c B).map Prod.snd) ⊗ₘ fibre U (joint U c B) =
      (gffLaw U (fun _ => c)).map fun h => (B h, h) := compProd_eq hU hB
  have hqm : Measurable fun h : Fld U => (B h, h) := hB.meas.prodMk measurable_id
  let := isProbability_gff hU c
  have hst : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
  have hsl : StandardBorelSpace Layer := P223.layer_standardBorel
  have hT : ∀ᵐ A ∂(joint U c B).map Prod.snd, Tame U A := by
    rw [joint_snd hB]
    exact ThickPoints.Ha.ae_map_of_ae hB.meas hB.tame
  have hT2 : ∀ᵐ q ∂((joint U c B).map Prod.snd) ⊗ₘ fibre U (joint U c B), Tame U q.1 := by
    rw [e]
    exact ThickPoints.Ha.ae_map_of_ae (Φ := fun q : Layer × Fld U => Tame U q.1) hqm hB.tame
  have hfin : IsFiniteMeasure (((joint U c B).map Prod.snd) ⊗ₘ fibre U (joint U c B)) := by
    rw [e]
    infer_instance
  have h2 := ae_compProd_of_null (P := fun q : Layer × Fld U => G q.1 q.2) (hm _ hfin hT2) (by
    filter_upwards [h1, hT] with A hA hA'
    exact hG A hA' _ inferInstance (prescribed_of_gen hU hA' hA))
  rw [e] at h2
  exact ae_of_ae_map hqm.aemeasurable h2

end CriticalFK.P1169
