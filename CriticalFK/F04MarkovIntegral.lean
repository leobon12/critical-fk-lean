import CriticalFK.F04PairMarkov
import CriticalFK.F04CauchyOperator

/-! # The transition identity against a bounded past-measurable weight. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Markov

lemma independent_integral {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → A} {V : Ω → B} (hU : Measurable U) {ν : Measure B} [SFinite ν]
    (hV : HasLaw V ν P) (hi : IndepFun U V P) {F : A × B → ℝ} (hF : Measurable F)
    (hint : Integrable (fun ω => F (U ω, V ω)) P) :
    (∫ ω, F (U ω, V ω) ∂P) = ∫ ω, (∫ v, F (U ω, v) ∂ν) ∂P := by
  have hu : HasLaw U (P.map U) P := hasLaw_map hU.aemeasurable
  haveI : IsProbabilityMeasure (P.map U) := hu.isProbabilityMeasure_iff.mp inferInstance
  have hp := hi.hasLaw_prod hu hV
  have hint' : Integrable F ((P.map U).prod ν) := by
    rw [← hp.map_eq]
    exact (integrable_map_measure hF.aestronglyMeasurable hp.aemeasurable).mpr hint
  calc
    _ = ∫ q, F q ∂(P.map U).prod ν := hp.integral_comp hF.aestronglyMeasurable
    _ = ∫ u, ∫ v, F (u, v) ∂ν ∂P.map U := integral_prod F hint'
    _ = _ := (hu.integral_comp
      hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).symm

theorem raw_weighted_transition {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    (s t : ℝ≥0) {W : CadlagPath → ℝ} (hW : Measurable[𝓕 s] W)
    {B : ℝ} (hB : ∀ w, |W w| ≤ B) {f : (ℝ × ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (z : ℝ × ℝ) :
    (∫ w, W w * f (z + w.val (s + t)) ∂P) =
      ∫ w, W w * Semigroup.pair t f (z + w.val s) ∂P := by
  letI := hP.1
  let U : CadlagPath → ℝ × (ℝ × ℝ) := fun w => (W w, w.val s)
  let V : CadlagPath → ℝ × ℝ := fun w => w.val (s + t) - w.val s
  have hmU : Measurable[𝓕 s] U := hW.prodMk (h𝓕.adapted s)
  have hmU' : Measurable U := hmU.mono (𝓕.le s) le_rfl
  have hmV : Measurable V :=
    ((measurable_pi_apply (s + t)).comp measurable_subtype_coe).sub
      ((measurable_pi_apply s).comp measurable_subtype_coe)
  have hi0 : IndepFun U (fun w (u : ℝ≥0) => w.val (s + u) - w.val s) P :=
    indep_of_indep_of_le_left (h𝓕.indep s) hmU.comap_le
  have hi : IndepFun U V P := hi0.comp measurable_id (measurable_pi_apply t)
  have hV : HasLaw V ((cauchyMeasure 0 (cauchyTimeScale t)).prod
      (cauchyMeasure 0 (cauchyTimeScale t))) P := by
    simpa only [add_tsub_cancel_left] using raw_pair_increment hP (s := s) (t := s + t) le_self_add
  let F : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ := fun q => q.1.1 * f (z + q.1.2 + q.2)
  have hF : Measurable F := measurable_fst.fst.mul
    (hf.comp ((measurable_const.add measurable_fst.snd).add measurable_snd))
  have he (w : CadlagPath) : F (U w, V w) = W w * f (z + w.val (s + t)) := by
    simp only [F, U, V]
    congr 2
    abel
  have hint : Integrable (fun w => F (U w, V w)) P := by
    apply Semigroup.bounded_integrable (hF.comp (hmU'.prodMk hmV))
      (C := B * C)
    intro w
    change |F (U w, V w)| ≤ B * C
    rw [he, abs_mul]
    exact mul_le_mul (hB w) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hB w))
  have h := independent_integral hmU' hV hi hF hint
  simp_rw [he] at h
  rw [h]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change (∫ v, W w * f (z + w.val s + v)
      ∂(cauchyMeasure 0 (cauchyTimeScale t)).prod (cauchyMeasure 0 (cauchyTimeScale t))) = _
    rw [integral_const_mul]
    rfl

#print axioms independent_integral
#print axioms raw_weighted_transition

end CriticalFK.F04.Markov
