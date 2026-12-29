import CriticalFK.P493CountableCoupling

/-! Two measurable vertex covers, controlled by one coupling of the two laws. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
variable {O X : Type*} [MeasurableSpace O] [MeasurableSpace X]

def parameterFlow (μ : Measure X) (B : ℕ → Set (O × X))
    (p : ℕ → O → ℝ≥0∞) (n : ℕ) (z : O × X) : ℝ≥0∞ :=
  matchingFlow μ (fun i => Prod.mk z.1 ⁻¹' B i) (fun i => p i z.1) n z.2

def countableBad (B : ℕ → Set (O × X)) : Set ((O × X) × ℕ) :=
  {z | z.1 ∈ B z.2}

theorem measurableSet_countableBad {B : ℕ → Set (O × X)}
    (hB : ∀ n, MeasurableSet (B n)) : MeasurableSet (countableBad B) := by
  have he : countableBad B = ⋃ n, B n ×ˢ {n} := by
    ext z
    simp [countableBad]
  rw [he]
  exact MeasurableSet.iUnion fun n => (hB n).prod (measurableSet_singleton n)

theorem parameter_cover (μ : Measure X) (B : ℕ → Set (O × X))
    (p : ℕ → O → ℝ≥0∞) {o : O} {x : X} {n : ℕ} (h : (o, x) ∈ B n) :
    (o, x) ∈ parameterRows μ B p ∨ (o, n) ∈ parameterColumns μ B p :=
  matching_cover μ _ _ h

theorem parameterRows_bound (ρ : Measure O) [SFinite ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) :
    (ρ.prod μ) (parameterRows μ B p) ≤
      ∫⁻ o, flowMass μ (fun n x => parameterFlow μ B p n (o, x)) ∂ρ := by
  rw [Measure.prod_apply (measurableSet_parameterRows μ hB hp)]
  apply lintegral_mono
  intro o
  exact matchingRows_bound μ (B := fun n => Prod.mk o ⁻¹' B n)
    (fun n => (hB n).preimage measurable_prodMk_left) (fun n => p n o)

theorem parameterColumns_bound (ρ : Measure O) (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) :
    countableDensityLaw ρ p (parameterColumns μ B p) ≤
      ∫⁻ o, flowMass μ (fun n x => parameterFlow μ B p n (o, x)) ∂ρ := by
  have hI : Measurable ((parameterColumns μ B p).indicator (1 : O × ℕ → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_parameterColumns μ hB hp)
  rw [← lintegral_indicator_one (measurableSet_parameterColumns μ hB hp),
    lintegral_countableDensityLaw' ρ hp hI]
  apply lintegral_mono
  intro o
  calc
    _ = ∑' n, (matchingColumns μ (fun i => Prod.mk o ⁻¹' B i)
        (fun i => p i o)).indicator (fun i => p i o) n := by
      apply tsum_congr
      intro n
      by_cases hn : (o, n) ∈ parameterColumns μ B p
      · have hn' : n ∈ matchingColumns μ (fun i => Prod.mk o ⁻¹' B i)
            (fun i => p i o) := hn
        simp only [indicator_of_mem hn, indicator_of_mem hn', Pi.one_apply, mul_one]
      · have hn' : n ∉ matchingColumns μ (fun i => Prod.mk o ⁻¹' B i)
            (fun i => p i o) := hn
        simp only [indicator_of_notMem hn, indicator_of_notMem hn', mul_zero]
    _ ≤ _ := matchingColumns_bound μ (B := fun n => Prod.mk o ⁻¹' B n)
      (fun n => (hB n).preimage measurable_prodMk_left) (fun n => p n o)

theorem completedCoupling_bad_lower (ρ : Measure O) [SFinite ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) :
    (2 : ℝ≥0∞)⁻¹ *
        (∫⁻ o, flowMass μ (fun n x => parameterFlow μ B p n (o, x)) ∂ρ) ≤
      completedCoupling ρ μ p (parameterFlow μ B p) (countableBad B) := by
  have hf (n : ℕ) : Measurable (parameterFlow μ B p n) :=
    measurable_matchingFlow_parameter μ hB hp n
  have hm : Measurable (fun o => flowMass μ (fun n x => parameterFlow μ B p n (o, x))) :=
    Measurable.ennreal_tsum fun n => (hf n).lintegral_prod_right'
  rw [← lintegral_const_mul _ hm]
  have he : (∫⁻ o, (2 : ℝ≥0∞)⁻¹ *
      flowMass μ (fun n x => parameterFlow μ B p n (o, x)) ∂ρ) =
      ∑' n, ∫⁻ z, (2 : ℝ≥0∞)⁻¹ * parameterFlow μ B p n z ∂ρ.prod μ := by
    simp only [flowMass, ← ENNReal.tsum_mul_left]
    have hhalf (n : ℕ) : Measurable (fun o => (2 : ℝ≥0∞)⁻¹ *
        ∫⁻ x, parameterFlow μ B p n (o, x) ∂μ) :=
      measurable_const.mul ((hf n).lintegral_prod_right' (ν := μ))
    rw [lintegral_tsum (fun n => (hhalf n).aemeasurable)]
    congr 1
    funext n
    have hhalf' : Measurable (fun z => (2 : ℝ≥0∞)⁻¹ * parameterFlow μ B p n z) :=
      measurable_const.mul (hf n)
    rw [lintegral_prod _ hhalf'.aemeasurable]
    apply lintegral_congr
    intro o
    exact (lintegral_const_mul _ ((hf n).comp measurable_prodMk_left)).symm
  have hI : Measurable ((countableBad B).indicator (1 : (O × X) × ℕ → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_countableBad hB)
  rw [he, ← lintegral_indicator_one (measurableSet_countableBad hB),
    completedCoupling, lintegral_countableDensityLaw _
      (measurable_completedFlow_parameter μ hp hf) hI]
  apply ENNReal.tsum_le_tsum
  intro n
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : z ∈ B n
  · rw [indicator_of_mem (show (z, n) ∈ countableBad B from hz), Pi.one_apply, mul_one]
    exact le_add_right le_rfl
  · have hez : parameterFlow μ B p n z = 0 :=
      matchingTake_eq_zero_of_notMem μ _ _ _ hz
    simp only [hez, mul_zero]
    exact bot_le

theorem measurable_exceptional_cover (ρ : Measure O) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    (hs : ∀ o, ∑' n, p n o = 1) :
    ∃ Q : Measure ((O × X) × ℕ), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = ρ.prod μ ∧
      Q.map (fun z => (z.1.1, z.2)) = countableDensityLaw ρ p ∧
      ∃ U : Set (O × X), ∃ W : Set (O × ℕ),
        MeasurableSet U ∧ MeasurableSet W ∧
        (ρ.prod μ) U ≤ 2 * Q (countableBad B) ∧
        countableDensityLaw ρ p W ≤ 2 * Q (countableBad B) ∧
        ∀ o x n, (o, x) ∈ B n → (o, x) ∈ U ∨ (o, n) ∈ W := by
  let f := parameterFlow μ B p
  have hf (n : ℕ) : Measurable (f n) := measurable_matchingFlow_parameter μ hB hp n
  have hr (o : O) (x : X) : ∑' n, f n (o, x) ≤ 1 := matchingFlow_tsum_le_one μ _ _ x
  have hc (o : O) (n : ℕ) : (∫⁻ x, f n (o, x) ∂μ) ≤ p n o := by
    rw [show (fun x => f n (o, x)) = matchingFlow μ
      (fun i => Prod.mk o ⁻¹' B i) (fun i => p i o) n from rfl,
      matchingFlow_integral μ (fun i => (hB i).preimage measurable_prodMk_left)]
    exact min_le_right _ _
  refine ⟨completedCoupling ρ μ p f, completedCoupling_probability ρ μ hp hs hf hr hc,
    completedCoupling_row ρ μ hp hs hf hr hc,
    completedCoupling_column ρ μ hp hf hr hc,
    parameterRows μ B p, parameterColumns μ B p,
    measurableSet_parameterRows μ hB hp, measurableSet_parameterColumns μ hB hp, ?_, ?_,
    fun o x n h => parameter_cover μ B p h⟩
  all_goals
    have h := completedCoupling_bad_lower ρ μ hB hp
    have h' := mul_le_mul (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) h bot_le bot_le
    have he : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [← mul_assoc, he, one_mul] at h'
  · exact (parameterRows_bound ρ μ hB hp).trans h'
  · exact (parameterColumns_bound ρ μ hB hp).trans h'

#print axioms measurable_exceptional_cover
end CriticalFK.P493
