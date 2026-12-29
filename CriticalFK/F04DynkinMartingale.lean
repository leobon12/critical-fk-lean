import CriticalFK.F04DynkinExpectation
import CriticalFK.F04TimeIntegrals

/-! # The Dynkin martingale for bounded tests of the raw Cauchy pair. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Markov
open CriticalFK.F04.Semigroup

def dynkin (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) : ℝ :=
  f (z + w.val t) - driftIntegral (pairGenerator f) z t w

lemma integral_indicator_one_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) (v : Ω → ℝ) :
    (∫ w, A.indicator (fun _ => (1 : ℝ)) w * v w ∂P) = ∫ w in A, v w ∂P := by
  have he : (fun w => A.indicator (fun _ => (1 : ℝ)) w * v w) = A.indicator v := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw]
  rw [he, integral_indicator hA]

theorem raw_dynkin_martingale {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    Martingale (dynkin f z) 𝓕 P := by
  letI := hP.1
  have hg : Continuous (pairGenerator f) :=
    (continuous_leftGenerator hf hC hK hL).add (continuous_rightGenerator hf hC hK hR)
  have hgb : ∀ q, |pairGenerator f q| ≤ 2 * ∫ u, envelope C K u := fun q =>
    ((abs_add_le _ _).trans (add_le_add (leftGenerator_bound hf.measurable hC hK hL q)
      (rightGenerator_bound hf.measurable hC hK hR q))).trans_eq (by ring)
  have hfm : ∀ t, Measurable[𝓕 t] (fun w : CadlagPath => f (z + w.val t)) := fun t =>
    hf.measurable.comp (measurable_const.add (h𝓕.adapted t))
  have hfi : ∀ t, Integrable (fun w : CadlagPath => f (z + w.val t)) P := fun t =>
    bounded_integrable ((hfm t).mono (𝓕.le t) le_rfl) fun w => hC _
  have hii : ∀ t, Integrable (driftIntegral (pairGenerator f) z t) P :=
    driftIntegral_integrable h𝓕 hg hgb z
  have had : StronglyAdapted 𝓕 (dynkin f z) := fun t =>
    ((hfm t).sub (driftIntegral_adapted h𝓕 hg z t)).stronglyMeasurable
  have hint : ∀ t, Integrable (dynkin f z t) P := fun t => (hfi t).sub (hii t)
  refine ⟨had, fun s t hst => ?_⟩
  apply (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t)
    (fun A _ _ => (hint s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
  intro A hA _
  have hA0 : MeasurableSet A := 𝓕.le s _ hA
  have hW : Measurable[𝓕 s] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hWb : ∀ w, |A.indicator (fun _ => (1 : ℝ)) w| ≤ 1 := fun w => by
    by_cases hw : w ∈ A <;> simp [hw]
  have hd := raw_dynkin_expectation hP h𝓕 hst hW hWb hf hC hK hL hR z
  simp_rw [integral_indicator_one_mul hA0] at hd
  rw [integral_time_swap (P := P.restrict A) hg.measurable hgb z] at hd
  have hIdiff : (∫ w in A, driftIntegral (pairGenerator f) z t w ∂P) -
      ∫ w in A, driftIntegral (pairGenerator f) z s w ∂P =
        ∫ w in A, (∫ r in (s : ℝ)..(t : ℝ), pairGenerator f (z + w.val r.toNNReal)) ∂P := by
    rw [← integral_sub (hii t).integrableOn (hii s).integrableOn]
    exact integral_congr_ae (ae_of_all _ fun w => driftIntegral_sub h𝓕 hg hgb z w s t)
  change (∫ w in A, f (z + w.val s) - driftIntegral (pairGenerator f) z s w ∂P) =
    ∫ w in A, f (z + w.val t) - driftIntegral (pairGenerator f) z t w ∂P
  rw [integral_sub (hfi s).integrableOn (hii s).integrableOn,
    integral_sub (hfi t).integrableOn (hii t).integrableOn]
  linarith

theorem dynkin_rightContinuous {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ)
    (w : CadlagPath) (t : ℝ≥0) : ContinuousWithinAt (fun u => dynkin f z u w) (Ici t) t := by
  have hg : Continuous (pairGenerator f) :=
    (continuous_leftGenerator hf hC hK hL).add (continuous_rightGenerator hf hC hK hR)
  have hgb : ∀ q, |pairGenerator f q| ≤ 2 * ∫ u, envelope C K u := fun q =>
    ((abs_add_le _ _).trans (add_le_add (leftGenerator_bound hf.measurable hC hK hL q)
      (rightGenerator_bound hf.measurable hC hK hR q))).trans_eq (by ring)
  have hc : ContinuousWithinAt (fun u => f (z + w.val u)) (Ici t) t :=
    continuousWithinAt_Ioi_iff_Ici.mp ((w.property.continuous_comp
      (hf.comp (continuous_const.add continuous_id))).isRightContinuous t)
  exact hc.sub (driftIntegral_continuous h𝓕 hg hgb z w).continuousAt.continuousWithinAt

#print axioms raw_dynkin_martingale
#print axioms dynkin_rightContinuous

end CriticalFK.F04.Markov
