import CriticalFK.S10DefsPalm
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! P1180: Bayes for an intensity which is preserved by a resampling. If the counted point does not
notice that the independent part of the sample is drawn again, its intensity reads the rest only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CriticalFK.P1180

variable {X Y Z T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]

/-- Finite measures given by two kernels agree once each set has almost surely the same mass. -/
theorem ae_kernel_eq [StandardBorelSpace T] {μ : Measure X} {κ θ : Kernel X T}
    (hfin : ∀ᵐ x ∂μ, κ x univ < ∞)
    (h : ∀ B, MeasurableSet B → ∀ᵐ x ∂μ, κ x B = θ x B) : ∀ᵐ x ∂μ, κ x = θ x := by
  have he := measurableEmbedding_embeddingReal T
  have h1 : ∀ᵐ x ∂μ, ∀ a b : ℚ, κ x (embeddingReal T ⁻¹' Ioo a b) = θ x (embeddingReal T ⁻¹' Ioo a b) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => h _ (he.measurable measurableSet_Ioo)
  filter_upwards [hfin, h1] with x hx h2
  have : IsFiniteMeasure (κ x) := ⟨hx⟩
  have h3 : (κ x).map (embeddingReal T) = (θ x).map (embeddingReal T) :=
    Real.measure_ext_Ioo_rat fun a b => by
      rw [Measure.map_apply he.measurable measurableSet_Ioo, Measure.map_apply he.measurable measurableSet_Ioo]
      exact h2 a b
  rw [← he.comap_map (κ x), h3, he.comap_map]

/-- Drawing the independent part again gives an exchangeable pair. -/
theorem exchange {μ : Measure X} [IsProbabilityMeasure μ] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {R : X → Y} {N : X → Z} (hR : Measurable R) (hN : Measurable N) {Ψ : Y × Z → X} (hΨ : Measurable Ψ)
    (hind : μ.map (fun x => (R x, N x)) = (μ.map R).prod ρ) (hrec : ∀ x, Ψ (R x, N x) = x)
    {F : X × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ z, F (x, Ψ (R x, z)) ∂ρ ∂μ = ∫⁻ x, ∫⁻ z, F (Ψ (R x, z), x) ∂ρ ∂μ := by
  have : IsProbabilityMeasure (μ.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have key : ∀ H : X × X → ℝ≥0∞, Measurable H →
      ∫⁻ x, ∫⁻ z, H (x, Ψ (R x, z)) ∂ρ ∂μ =
        ∫⁻ y, ∫⁻ a, ∫⁻ b, H (Ψ (y, a), Ψ (y, b)) ∂ρ ∂ρ ∂(μ.map R) := by
    intro H hH
    have hm : Measurable fun q : (Y × Z) × Z => H (Ψ q.1, Ψ (q.1.1, q.2)) :=
      hH.comp ((hΨ.comp measurable_fst).prodMk (hΨ.comp (measurable_fst.fst.prodMk measurable_snd)))
    have hm2 : Measurable fun q : Y × Z => ∫⁻ b, H (Ψ q, Ψ (q.1, b)) ∂ρ := hm.lintegral_prod_right'
    have h1 : ∫⁻ x, ∫⁻ z, H (x, Ψ (R x, z)) ∂ρ ∂μ =
        ∫⁻ q, ∫⁻ b, H (Ψ q, Ψ (q.1, b)) ∂ρ ∂(μ.map fun x => (R x, N x)) := by
      rw [lintegral_map hm2 (hR.prodMk hN)]
      simp only [hrec]
    rw [h1, hind, lintegral_prod _ hm2.aemeasurable]
  rw [key F hF, show (∫⁻ x, ∫⁻ z, F (Ψ (R x, z), x) ∂ρ ∂μ) = _ from
    key (fun q => F (q.2, q.1)) (hF.comp measurable_swap)]
  refine lintegral_congr fun y => ?_
  exact lintegral_lintegral_swap (hF.comp ((hΨ.comp (measurable_const.prodMk measurable_fst)).prodMk
    (hΨ.comp (measurable_const.prodMk measurable_snd)))).aemeasurable

/-- The intensity after averaging over the part which is drawn again. -/
def average (ρ : Measure Z) (Ψ : Y × Z → X) (κ : Kernel X T) : Kernel Y T :=
  κ ∘ₖ (Kernel.id ×ₖ Kernel.const Y ρ).map Ψ

theorem average_apply {ρ : Measure Z} [IsProbabilityMeasure ρ] {Ψ : Y × Z → X} (hΨ : Measurable Ψ)
    (κ : Kernel X T) (y : Y) {B : Set T} (hB : MeasurableSet B) :
    average ρ Ψ κ y B = ∫⁻ z, κ (Ψ (y, z)) B ∂ρ := by
  have hm : Measurable fun q : Y × Z => κ (Ψ q) B := (κ.measurable_coe hB).comp hΨ
  unfold average
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.map_apply _ hΨ, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, lintegral_map (κ.measurable_coe hB) hΨ,
    lintegral_prod _ hm.aemeasurable, lintegral_dirac' _ hm.lintegral_prod_right']

/-- **Bayes.** -/
theorem intensity_reads [StandardBorelSpace T] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {R : X → Y} {N : X → Z} (hR : Measurable R) (hN : Measurable N) {Ψ : Y × Z → X} (hΨ : Measurable Ψ)
    (hind : μ.map (fun x => (R x, N x)) = (μ.map R).prod ρ) (hrec : ∀ x, Ψ (R x, N x) = x)
    (κ : Kernel X T) [IsSFiniteKernel κ] (hfin : (μ.compProd κ) univ < ∞)
    (hinv : ∀ (A : Set X) (B : Set T), MeasurableSet A → MeasurableSet B →
      ∫⁻ q, ∫⁻ z, (A ×ˢ B).indicator 1 (Ψ (R q.1, z), q.2) ∂ρ ∂(μ.compProd κ) = (μ.compProd κ) (A ×ˢ B)) :
    ∀ᵐ x ∂μ, κ x = average ρ Ψ κ (R x) := by
  have hf1 : ∫⁻ x, κ x univ ∂μ < ∞ := by
    rw [Measure.compProd_apply MeasurableSet.univ] at hfin
    exact hfin
  have hfin' : ∀ᵐ x ∂μ, κ x univ < ∞ := ae_lt_top (κ.measurable_coe MeasurableSet.univ) hf1.ne
  have key : ∀ B, MeasurableSet B → ∀ᵐ x ∂μ, κ x B = ((average ρ Ψ κ).comap R hR) x B := by
    intro B hB
    have hκ := κ.measurable_coe hB
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hκ (Kernel.measurable_coe _ hB) fun A hA _ => ?_
    have h1 : ∫⁻ x in A, κ x B ∂μ = (μ.compProd κ) (A ×ˢ B) := (Measure.compProd_apply_prod hA hB).symm
    have hmi : Measurable ((A ×ˢ B).indicator (1 : X × T → ℝ≥0∞)) := measurable_one.indicator (hA.prod hB)
    have hm : Measurable fun q : (X × T) × Z => (A ×ˢ B).indicator (1 : X × T → ℝ≥0∞) (Ψ (R q.1.1, q.2), q.1.2) :=
      hmi.comp ((hΨ.comp ((hR.comp measurable_fst.fst).prodMk measurable_snd)).prodMk measurable_fst.snd)
    have hmA : Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hA
    have hs : ∀ (x : X) (t : T) (x' : X), (A ×ˢ B).indicator (1 : X × T → ℝ≥0∞) (x', t) =
        A.indicator 1 x' * B.indicator 1 t := fun x t x' => by
      by_cases ha : x' ∈ A <;> by_cases hb : t ∈ B <;> simp [ha, hb]
    have h2 : (μ.compProd κ) (A ×ˢ B) =
        ∫⁻ x, ∫⁻ z, A.indicator 1 (Ψ (R x, z)) * κ x B ∂ρ ∂μ := by
      rw [← hinv A B hA hB, Measure.lintegral_compProd hm.lintegral_prod_right']
      refine lintegral_congr fun x => ?_
      have hmz : Measurable fun z => A.indicator (1 : X → ℝ≥0∞) (Ψ (R x, z)) :=
        hmA.comp (hΨ.comp (measurable_const.prodMk measurable_id))
      simp only [hs x]
      simp_rw [lintegral_mul_const _ hmz]
      rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
    have h3 : ∫⁻ x, ∫⁻ z, A.indicator 1 (Ψ (R x, z)) * κ x B ∂ρ ∂μ =
        ∫⁻ x, ∫⁻ z, A.indicator 1 x * κ (Ψ (R x, z)) B ∂ρ ∂μ :=
      exchange hR hN hΨ hind hrec (F := fun q => A.indicator 1 q.2 * κ q.1 B)
        ((hmA.comp measurable_snd).mul (hκ.comp measurable_fst))
    rw [h1, h2, h3, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    have hmk : Measurable fun z => κ (Ψ (R x, z)) B :=
      hκ.comp (hΨ.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul _ hmk]
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
      exact (average_apply hΨ κ (R x) hB).symm
    · simp only [indicator_of_notMem hx, zero_mul]
  exact ae_kernel_eq hfin' key

end CriticalFK.P1180
