import CriticalFK.P207PairKernel
import CriticalFK.P206CharacterWindows

/-! Conditional Gaussian characters with an a.e. measurable retained record.
The chosen mean need not be assumed measurable in advance. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P207

theorem aemeasurable_descend_ae
    {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {μ : Measure X} [SFinite μ]
    {R : X → Y} (hR : AEMeasurable R μ) {f : Y → Z}
    (h : AEMeasurable (fun x => f (R x)) μ) :
    AEMeasurable f (μ.map R) := by
  have hm : μ.map R = μ.map (hR.mk R) := Measure.map_congr hR.ae_eq_mk
  rw [hm]
  apply P205.aem_descend hR.measurable_mk
  exact h.congr (hR.ae_eq_mk.mono fun x hx => congrArg f hx)

theorem gaussian_parameters_measurable_ae_windows
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} [SFinite μ] {R : X → Y} (hR : AEMeasurable R μ)
    [SigmaFinite (μ.map R)] {F : X → ℝ} (hF : AEMeasurable F μ)
    {a v : Y → ℝ}
    (h : ∀ E : Set Y, MeasurableSet E → μ (R ⁻¹' E) < ∞ → ∀ c : ℝ,
      (∫ x in R ⁻¹' E, cis (c * F x) ∂μ) =
        ∫ x in R ⁻¹' E, charGaussian (c * a (R x)) (c ^ 2 * v (R x)) ∂μ) :
    AEMeasurable a (μ.map R) ∧ AEMeasurable v (μ.map R) := by
  let E := spanningSets (μ.map R)
  have hE : ∀ n, MeasurableSet (E n) := measurableSet_spanningSets _
  have hfin : ∀ n, μ (R ⁻¹' E n) < ∞ := fun n => by
    rw [← Measure.map_apply_of_aemeasurable hR (hE n)]
    exact measure_spanningSets_lt_top _ n
  have hlocal : ∀ n, AEMeasurable (fun x => a (R x)) (μ.restrict (R ⁻¹' E n)) ∧
      AEMeasurable (fun x => v (R x)) (μ.restrict (R ⁻¹' E n)) := by
    intro n
    letI : IsFiniteMeasure (μ.restrict (R ⁻¹' E n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfin n⟩
    exact P206.gaussian_parameters_measurable_finite hF.restrict (h (E n) (hE n) (hfin n))
  have hcover : ⋃ n, R ⁻¹' E n = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  exact ⟨aemeasurable_descend_ae hR (P205.aem_of_windows hcover fun n => (hlocal n).1),
    aemeasurable_descend_ae hR (P205.aem_of_windows hcover fun n => (hlocal n).2)⟩

theorem kernel_gaussian_character_of_ae_windows
    {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (R : X → Y) (H : X → Z)
    (hR : AEMeasurable R μ) (hH : AEMeasurable H μ) [SigmaFinite (μ.map R)]
    (K : Kernel Y Z) [IsMarkovKernel K]
    (hj : μ.map (fun x => (R x, H x)) = (μ.map R).compProd K)
    (f : Z → ℝ) (hf : Measurable f) (a v : Y → ℝ)
    (hv : ∀ᵐ y ∂μ.map R, 0 ≤ v y)
    (h : ∀ E : Set Y, MeasurableSet E → μ (R ⁻¹' E) < ∞ → ∀ c : ℝ,
      (∫ x in R ⁻¹' E, cis (c * f (H x)) ∂μ) =
        ∫ x in R ⁻¹' E, charGaussian (c * a (R x)) (c ^ 2 * v (R x)) ∂μ) :
    (fun y => ∫ z, cis (f z) ∂K y) =ᵐ[μ.map R]
      fun y => charGaussian (a y) (v y) := by
  have hp := gaussian_parameters_measurable_ae_windows hR (hf.comp_aemeasurable hH) h
  have hc : Continuous (fun z : ℝ × ℝ => charGaussian z.1 z.2) := by
    unfold charGaussian
    fun_prop
  have hg := (hc.measurable.comp_aemeasurable (hp.1.prodMk hp.2)).aestronglyMeasurable
  refine kernel_character_of_ae_windows μ R H hR hH K hj (fun z => cis (f z))
    (Lib.N27_1Fin.cis_cont.measurable.comp hf)
    (fun _ => (Lib.N27_1Fin.norm_cis_one _).le) _ hg ?_ ?_
  · filter_upwards [hv] with y hy
    apply P202.norm_charGaussian_le
    exact hy
  · intro E hE hfin
    simpa only [one_mul, one_pow] using h E hE hfin 1

end CriticalFK.P207
