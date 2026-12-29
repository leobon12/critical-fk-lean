import CriticalFK.P206CharacterMeasurable
import CriticalFK.P206Disintegrate
import CriticalFK.P205Carath

/-! Finite-window Gaussian identities provide their own measurable parameters.
No measurable choice of conformal charts is required by these lemmas. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206

theorem gaussian_parameters_measurable_finite
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F a v : Ω → ℝ} (hF : AEMeasurable F μ)
    (h : ∀ c : ℝ, (∫ x, cis (c * F x) ∂μ) =
      ∫ x, charGaussian (c * a x) (c ^ 2 * v x) ∂μ) :
    AEMeasurable a μ ∧ AEMeasurable v μ := by
  by_cases h0 : μ = 0
  · subst μ
    exact ⟨aemeasurable_zero_measure, aemeasurable_zero_measure⟩
  let : NeZero μ := ⟨h0⟩
  have hp := gaussian_parameters_measurable (μ := (μ univ)⁻¹ • μ) (a := a) (v := v)
    (hF.smul_measure _) (fun c => by
      simp only [integral_smul_measure, h c])
  have hc : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ univ)
  exact ⟨(aemeasurable_smul_measure_iff hc).mp hp.1,
    (aemeasurable_smul_measure_iff hc).mp hp.2⟩

/-- Exhaust the record marginal, not merely the sample measure. -/
theorem gaussian_parameters_measurable_windows
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} [SFinite μ] {R : X → Y} (hR : Measurable R)
    [SigmaFinite (μ.map R)] {F : X → ℝ} (hF : AEMeasurable F μ)
    {a v : Y → ℝ}
    (h : ∀ E : Set Y, MeasurableSet E → μ (R ⁻¹' E) < ∞ → ∀ c : ℝ,
      (∫ x in R ⁻¹' E, cis (c * F x) ∂μ) =
        ∫ x in R ⁻¹' E, charGaussian (c * a (R x)) (c ^ 2 * v (R x)) ∂μ) :
    AEMeasurable a (μ.map R) ∧ AEMeasurable v (μ.map R) := by
  let E := spanningSets (μ.map R)
  have hE : ∀ n, MeasurableSet (E n) := measurableSet_spanningSets _
  have hfin : ∀ n, μ (R ⁻¹' E n) < ∞ := fun n => by
    rw [← Measure.map_apply hR (hE n)]
    exact measure_spanningSets_lt_top _ n
  have hlocal : ∀ n, AEMeasurable (fun x => a (R x)) (μ.restrict (R ⁻¹' E n)) ∧
      AEMeasurable (fun x => v (R x)) (μ.restrict (R ⁻¹' E n)) := by
    intro n
    let : IsFiniteMeasure (μ.restrict (R ⁻¹' E n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfin n⟩
    exact gaussian_parameters_measurable_finite hF.restrict (h (E n) (hE n) (hfin n))
  have hcover : ⋃ n, R ⁻¹' E n = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  exact ⟨P205.aem_descend hR (P205.aem_of_windows hcover fun n => (hlocal n).1),
    P205.aem_descend hR (P205.aem_of_windows hcover fun n => (hlocal n).2)⟩

/-- A Gaussian finite-window prescription identifies the conditional
character even when its formula was initially defined by arbitrary choices. -/
theorem kernel_gaussian_character_of_windows
    {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (R : X → Y) (H : X → Z)
    (hR : Measurable R) (hH : AEMeasurable H μ) [SigmaFinite (μ.map R)]
    (K : Kernel Y Z) [IsMarkovKernel K]
    (hj : μ.map (fun x => (R x, H x)) = (μ.map R).compProd K)
    (f : Z → ℝ) (hf : Measurable f) (a v : Y → ℝ)
    (hv : ∀ᵐ y ∂μ.map R, 0 ≤ v y)
    (h : ∀ E : Set Y, MeasurableSet E → μ (R ⁻¹' E) < ∞ → ∀ c : ℝ,
      (∫ x in R ⁻¹' E, cis (c * f (H x)) ∂μ) =
        ∫ x in R ⁻¹' E, charGaussian (c * a (R x)) (c ^ 2 * v (R x)) ∂μ) :
    (fun y => ∫ z, cis (f z) ∂K y) =ᵐ[μ.map R]
      fun y => charGaussian (a y) (v y) := by
  have hp := gaussian_parameters_measurable_windows hR (hf.comp_aemeasurable hH) h
  have hc : Continuous (fun z : ℝ × ℝ => charGaussian z.1 z.2) := by
    unfold charGaussian
    fun_prop
  have hg := (hc.measurable.comp_aemeasurable (hp.1.prodMk hp.2)).aestronglyMeasurable
  refine kernel_character_of_windows μ R H hR hH K hj (fun z => cis (f z))
    ((by unfold cis; fun_prop : Continuous cis).measurable.comp hf)
    (fun _ => by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]) _ hg ?_ ?_
  · filter_upwards [hv] with y hy
    rw [Lib.N21_3.norm_charGaussian_cm]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · intro E hE hfin
    simpa only [one_mul, one_pow] using h E hE hfin 1

end CriticalFK.P206
