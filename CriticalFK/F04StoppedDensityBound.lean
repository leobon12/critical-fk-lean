import CriticalFK.F04LocalLawConsistency

/-! # Bounds on local transformed probabilities at an intermediate stop. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

theorem integrable_power_before_exit {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) {σ : CadlagPath → ℝ≥0} (hm : Measurable σ)
    (hle : ∀ w, σ w ≤ boxExit z a b T w) (k : ℕ) :
    Integrable (fun w => killedPower k (z + w.val (σ w))) P := by
  letI := hP.1
  have hv : Measurable (fun w : CadlagPath => killedPower k (z + w.val (σ w))) :=
    (measurable_killedPower k).comp
      (measurable_const.add (measurable_cadlag_evaluation.comp (measurable_id.prodMk hm)))
  apply (integrable_const ((a ^ k)⁻¹)).mono' hv.aestronglyMeasurable
  filter_upwards [raw_killedPower_stopped_bound hP ha hz T k] with w hw
  exact hw (σ w) (hle w)

theorem localLaw_at_stop {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) {σ : CadlagPath → ℝ≥0} (hm : Measurable σ)
    (hσ : IsStoppingTime 𝓕.rightCont (fun w => (σ w : WithTop ℝ≥0)))
    (hle : ∀ w, σ w ≤ boxExit z a b T w)
    {A : Set CadlagPath} (hA : MeasurableSet[hσ.measurableSpace] A) :
    localLaw P z a b T A = ENNReal.ofReal ((killedPower 2 z)⁻¹) *
      ∫⁻ w in A, ENNReal.ofReal (killedPower 2 (z + w.val (σ w))) ∂P := by
  rw [localLaw_apply hP ha hz T (hσ.measurableSpace_le _ hA),
    ← boxExit_harmonic_sampling hP h𝓕 ha hz T hm hσ hle hA,
    ENNReal.ofReal_mul (inv_nonneg.mpr (killedPower_nonneg 2 z)),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_power_before_exit hP ha hz T hm hle 2).integrableOn
      (ae_of_all _ fun w => killedPower_nonneg 2 _)]

theorem localLaw_at_stop_le {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) {σ : CadlagPath → ℝ≥0} (hm : Measurable σ)
    (hσ : IsStoppingTime 𝓕.rightCont (fun w => (σ w : WithTop ℝ≥0)))
    (hle : ∀ w, σ w ≤ boxExit z a b T w)
    {A B : Set CadlagPath} (hA : MeasurableSet[hσ.measurableSpace] A) (hAB : A ⊆ B)
    {C : ℝ} (hC : ∀ w ∈ A, killedPower 2 (z + w.val (σ w)) ≤ C) :
    localLaw P z a b T A ≤ ENNReal.ofReal ((killedPower 2 z)⁻¹ * C) * P B := by
  rw [localLaw_at_stop hP h𝓕 ha hz T hm hσ hle hA,
    ENNReal.ofReal_mul (inv_nonneg.mpr (killedPower_nonneg 2 z)), mul_assoc]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal C ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hσ.measurableSpace_le _ hA)] with w hw
      exact ENNReal.ofReal_le_ofReal (hC w hw)
    _ = ENNReal.ofReal C * P A := by simp
    _ ≤ ENNReal.ofReal C * P B := mul_le_mul_right (measure_mono hAB) _

lemma killedPower_two_le_of_sum {ε : ℝ} (hε : 0 < ε) {z : ℝ × ℝ}
    (hz : ε ≤ z.1 + z.2) : killedPower 2 z ≤ (ε ^ 2)⁻¹ := by
  by_cases hp : z ∈ positiveQuadrant
  · simp only [killedPower, if_pos hp]
    apply inv_anti₀ (sq_pos_of_pos hε)
    exact pow_le_pow_left₀ hε.le hz 2
  · simp only [killedPower, if_neg hp]
    positivity

#print axioms localLaw_at_stop_le

end CriticalFK.F04.Localization
