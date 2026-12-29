import CriticalFK.P493Greedy

/-! Completion of half a subcoupling, with a uniformly positive remaining mass. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
variable {X : Type*} [MeasurableSpace X]

def flowMass (μ : Measure X) (f : ℕ → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, ∫⁻ x, f n x ∂μ

theorem flowMass_eq (μ : Measure X) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : flowMass μ f = ∫⁻ x, ∑' n, f n x ∂μ :=
  (lintegral_tsum fun n => (hf n).aemeasurable).symm

theorem flowMass_le_one (μ : Measure X) [IsProbabilityMeasure μ]
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hrow : ∀ x, ∑' n, f n x ≤ 1) : flowMass μ f ≤ 1 := by
  rw [flowMass_eq μ hf]
  simpa using (lintegral_mono hrow : (∫⁻ x, ∑' n, f n x ∂μ) ≤ ∫⁻ _ : X, 1 ∂μ)

def flowReserve (μ : Measure X) (f : ℕ → X → ℝ≥0∞) : ℝ≥0∞ :=
  1 - (2 : ℝ≥0∞)⁻¹ * flowMass μ f

def completedFlow (μ : Measure X) (p : ℕ → ℝ≥0∞) (f : ℕ → X → ℝ≥0∞)
    (n : ℕ) (x : X) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * f n x + (1 - (2 : ℝ≥0∞)⁻¹ * ∑' i, f i x) *
    ((p n - (2 : ℝ≥0∞)⁻¹ * ∫⁻ y, f n y ∂μ) / flowReserve μ f)

theorem half_mul_le {a : ℝ≥0∞} (h : a ≤ 1) : (2 : ℝ≥0∞)⁻¹ * a ≤ 2⁻¹ := by
  simpa using (mul_le_mul le_rfl h bot_le bot_le :
    (2 : ℝ≥0∞)⁻¹ * a ≤ (2 : ℝ≥0∞)⁻¹ * 1)

theorem flowReserve_pos (μ : Measure X) [IsProbabilityMeasure μ]
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hrow : ∀ x, ∑' n, f n x ≤ 1) : 0 < flowReserve μ f := by
  apply tsub_pos_of_lt
  exact (half_mul_le (flowMass_le_one μ hf hrow)).trans_lt (by norm_num)

theorem flowReserve_ne_top (μ : Measure X) (f : ℕ → X → ℝ≥0∞) :
    flowReserve μ f ≠ ∞ := ne_top_of_le_ne_top (by norm_num) tsub_le_self

theorem measurable_completedFlow (μ : Measure X) (p : ℕ → ℝ≥0∞)
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    Measurable (completedFlow μ p f n) :=
  (measurable_const.mul (hf n)).add
    ((measurable_const.sub (measurable_const.mul (Measurable.ennreal_tsum hf))).mul
      measurable_const)

theorem completedFlow_integral (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℕ → ℝ≥0∞} {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hrow : ∀ x, ∑' n, f n x ≤ 1)
    (hcol : ∀ n, (∫⁻ x, f n x ∂μ) ≤ p n) (n : ℕ) :
    (∫⁻ x, completedFlow μ p f n x ∂μ) = p n := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by norm_num
  have htot : (2 : ℝ≥0∞)⁻¹ * flowMass μ f ≤ 1 :=
    (half_mul_le (flowMass_le_one μ hf hrow)).trans hhalf
  have hs : Measurable (fun x => (2 : ℝ≥0∞)⁻¹ * ∑' i, f i x) :=
    measurable_const.mul (Measurable.ennreal_tsum hf)
  have hsint : (∫⁻ x, (2 : ℝ≥0∞)⁻¹ * ∑' i, f i x ∂μ) =
      (2 : ℝ≥0∞)⁻¹ * flowMass μ f := by
    rw [lintegral_const_mul _ (Measurable.ennreal_tsum hf), ← flowMass_eq μ hf]
  have hrem : (∫⁻ x, (1 - (2 : ℝ≥0∞)⁻¹ * ∑' i, f i x) ∂μ) = flowReserve μ f := by
    rw [lintegral_sub hs (by rw [hsint]; exact ne_top_of_le_ne_top (by norm_num) htot)
      (Filter.Eventually.of_forall fun x => (half_mul_le (hrow x)).trans hhalf), hsint]
    simp [flowReserve]
  have hfirst : Measurable (fun x => (2 : ℝ≥0∞)⁻¹ * f n x) := measurable_const.mul (hf n)
  have hremm : Measurable (fun x => 1 - (2 : ℝ≥0∞)⁻¹ * ∑' i, f i x) :=
    measurable_const.sub hs
  unfold completedFlow
  rw [lintegral_add_left hfirst, lintegral_const_mul _ (hf n),
    lintegral_mul_const _ hremm, hrem,
    ENNReal.mul_div_cancel (ne_of_gt (flowReserve_pos μ hf hrow)) (flowReserve_ne_top μ f)]
  apply add_tsub_cancel_of_le
  exact (mul_le_of_le_one_left' hhalf).trans (hcol n)

theorem completedFlow_tsum (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℕ → ℝ≥0∞} (hp : ∑' n, p n = 1)
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hrow : ∀ x, ∑' n, f n x ≤ 1)
    (hcol : ∀ n, (∫⁻ x, f n x ∂μ) ≤ p n) (x : X) :
    ∑' n, completedFlow μ p f n x = 1 := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by norm_num
  have htot : (2 : ℝ≥0∞)⁻¹ * flowMass μ f ≤ 1 :=
    (half_mul_le (flowMass_le_one μ hf hrow)).trans hhalf
  have hm : (∑' n, (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, f n x ∂μ) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ne_top_of_le_ne_top (by norm_num) htot
  have he : (∑' n, (p n - (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, f n x ∂μ)) = flowReserve μ f := by
    rw [ENNReal.tsum_sub hm, hp, ENNReal.tsum_mul_left]
    · rfl
    · intro n
      exact (mul_le_of_le_one_left' hhalf).trans (hcol n)
  simp only [completedFlow, div_eq_mul_inv, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right]
  rw [he, ENNReal.mul_inv_cancel (ne_of_gt (flowReserve_pos μ hf hrow))
    (flowReserve_ne_top μ f), mul_one]
  exact add_tsub_cancel_of_le ((half_mul_le (hrow x)).trans hhalf)

#print axioms completedFlow_integral
#print axioms completedFlow_tsum
end CriticalFK.P493
