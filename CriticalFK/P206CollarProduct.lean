import CriticalFK.P206Finite
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The measure estimate used for disjoint collar windows on paper p. 89. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P206

/-- A rectangular shape window in the conditional product, integrated
against the first observation's joint law. -/
theorem conditional_product_rectangle
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SFinite μ]
    (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel A C) [IsSFiniteKernel η]
    {E : Set B} {F : Set C} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (μ.compProd (κ.prod η)) (Prod.snd ⁻¹' (E ×ˢ F)) =
      ∫⁻ x in Prod.snd ⁻¹' E, η x.1 F ∂μ.compProd κ := by
  rw [Measure.compProd_apply (measurable_snd (hE.prod hF))]
  rw [← lintegral_indicator (measurable_snd hE)]
  have hm : Measurable ((Prod.snd ⁻¹' E).indicator
      (fun x : A × B => η x.1 F)) :=
    ((η.measurable_coe hF).comp measurable_fst).indicator (measurable_snd hE)
  rw [Measure.lintegral_compProd hm]
  apply lintegral_congr
  intro a
  change (κ.prod η) a (E ×ˢ F) = _
  rw [Kernel.prod_apply_prod]
  have he : (fun b => (Prod.snd ⁻¹' E).indicator (fun x => η x.1 F) (a, b)) =
      E.indicator (fun _ => η a F) := rfl
  rw [he, lintegral_indicator_const hE, mul_comm]

/-- A bounded density on the first observation's collar law, together
with locality of the second window's intensity, controls the product mass.
The bound includes the mass of the first observation window. -/
theorem conditional_product_rectangle_le_of_local_density
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [SFinite μ]
    (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel A C) [IsSFiniteKernel η]
    {E : Set B} {F : Set C} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (R : A → D) (hR : Measurable R)
    (g : D → ℝ≥0∞) (hg : Measurable g)
    (hloc : ∀ᵐ a ∂μ, η a F = g (R a))
    (c : ℝ≥0∞)
    (hbound : ((μ.compProd κ).restrict (Prod.snd ⁻¹' E)).map
      (fun x => R x.1) ≤ c • μ.map R) :
    (μ.compProd (κ.prod η)) (Prod.snd ⁻¹' (E ×ˢ F)) ≤
      c * (μ.compProd η) (Prod.snd ⁻¹' F) := by
  rw [conditional_product_rectangle μ κ η hE hF]
  have hloc' : ∀ᵐ x ∂μ.compProd κ, η x.1 F = g (R x.1) := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun ((η.measurable_coe hF).comp measurable_fst)
        (hg.comp (hR.comp measurable_fst)))
    filter_upwards [hloc] with a ha
    exact Filter.Eventually.of_forall fun _ => ha
  calc
    _ = ∫⁻ x in Prod.snd ⁻¹' E, g (R x.1) ∂μ.compProd κ :=
      lintegral_congr_ae (ae_restrict_of_ae hloc')
    _ = ∫⁻ d, g d ∂((μ.compProd κ).restrict (Prod.snd ⁻¹' E)).map
        (fun x => R x.1) := (lintegral_map hg (hR.comp measurable_fst)).symm
    _ ≤ ∫⁻ d, g d ∂c • μ.map R := lintegral_mono' hbound le_rfl
    _ = c * ∫⁻ a, g (R a) ∂μ := by
      rw [lintegral_smul_measure, lintegral_map hg hR]
      rfl
    _ = c * ∫⁻ a, η a F ∂μ := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [hloc] with a ha using ha.symm
    _ = c * (μ.compProd η) (Prod.snd ⁻¹' F) := by
      rw [Measure.compProd_apply (measurable_snd hF)]
      rfl

/-- Countably many finite rectangular shape windows suffice even when the
good-pair predicate was not separately proved Borel. -/
theorem sigmaFinite_shapes_of_rectangle_cover
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure (A × (B × C))) (G : Set (A × (B × C)))
    (E : ℕ → Set B) (F : ℕ → Set C)
    (hE : ∀ n, MeasurableSet (E n)) (hF : ∀ n, MeasurableSet (F n))
    (hfin : ∀ n, μ (Prod.snd ⁻¹' (E n ×ˢ F n)) < ∞)
    (hcover : ∀ x ∈ G, ∃ n, x.2.1 ∈ E n ∧ x.2.2 ∈ F n) :
    SigmaFinite ((μ.restrict G).map Prod.snd) := by
  apply P204.sigmaFinite_of_ae_cover _ (fun n => E n ×ˢ F n)
  · intro n
    rw [Measure.map_apply measurable_snd ((hE n).prod (hF n))]
    exact (Measure.restrict_le_self _).trans_lt (hfin n)
  · have hbad : (μ.restrict G).map Prod.snd (⋃ n, E n ×ˢ F n)ᶜ = 0 := by
      rw [Measure.map_apply measurable_snd ((MeasurableSet.iUnion
        fun n => (hE n).prod (hF n)).compl), Measure.restrict_apply
          (measurable_snd ((MeasurableSet.iUnion fun n => (hE n).prod (hF n)).compl))]
      have he : Prod.snd ⁻¹' (⋃ n, E n ×ˢ F n)ᶜ ∩ G = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hG⟩
        obtain ⟨n, hn⟩ := hcover x hG
        exact hx (mem_iUnion.mpr ⟨n, hn⟩)
      rw [he, measure_empty]
    filter_upwards [ae_iff.mpr hbad] with x hx
    simpa only [mem_iUnion, mem_prod] using hx

end CriticalFK.P206
