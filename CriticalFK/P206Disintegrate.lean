import CriticalFK.P206DensityWindows
import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.N22_1GivenIntensity
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Disintegration and characteristic tests on sigma-finite observation windows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206

theorem exists_record_kernel
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) (R : X → Y) (H : X → Z)
    (hR : Measurable R) (hH : AEMeasurable H μ) [SigmaFinite (μ.map R)] :
    ∃ K : Kernel Y Z, ∃ _ : IsMarkovKernel K,
      μ.map (fun x => (R x, H x)) = (μ.map R).compProd K := by
  obtain ⟨K, hK, hg⟩ := Lib.N22_1.exists_sigmaFinite_given
    (P := μ) hR hH.measurable_mk
  let := hK
  have hj := Lib.N22_1.given_sigmaFinite_pair hR hH.measurable_mk hg
  refine ⟨K, hK, ?_⟩
  rw [← hj]
  exact Measure.map_congr (hH.ae_eq_mk.mono fun x hx => Prod.ext rfl hx)

/-- Finite-window characteristic identities determine each conditional
character under a sigma-finite record marginal. -/
theorem kernel_character_of_windows
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (R : X → Y) (H : X → Z)
    (hR : Measurable R) (hH : AEMeasurable H μ) [SigmaFinite (μ.map R)]
    (K : Kernel Y Z) [IsMarkovKernel K]
    (hj : μ.map (fun x => (R x, H x)) = (μ.map R).compProd K)
    (f : Z → ℂ) (hf : Measurable f) (hfb : ∀ z, ‖f z‖ ≤ 1)
    (g : Y → ℂ) (hg : AEStronglyMeasurable g (μ.map R))
    (hgb : ∀ᵐ y ∂μ.map R, ‖g y‖ ≤ 1)
    (hchar : ∀ E : Set Y, MeasurableSet E → μ (R ⁻¹' E) < ∞ →
      (∫ x in R ⁻¹' E, f (H x) ∂μ) = ∫ x in R ⁻¹' E, g (R x) ∂μ) :
    (fun y => ∫ z, f z ∂K y) =ᵐ[μ.map R] g := by
  have hfm : StronglyMeasurable (fun y => ∫ z, f z ∂K y) :=
    hf.stronglyMeasurable.integral_kernel
  have hb : ∀ y, ‖∫ z, f z ∂K y‖ ≤ 1 := fun y => by
    simpa using (norm_integral_le_of_norm_le_const (μ := K y) (.of_forall hfb))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro E _ hfin
    let : IsFiniteMeasure ((μ.map R).restrict E) := ⟨by simpa using hfin⟩
    exact Integrable.of_bound hfm.aestronglyMeasurable 1 (.of_forall hb)
  · intro E _ hfin
    let : IsFiniteMeasure ((μ.map R).restrict E) := ⟨by simpa using hfin⟩
    exact Integrable.of_bound hg.restrict 1 (ae_restrict_of_ae hgb)
  · intro E hE hfin
    have hpre : μ (R ⁻¹' E) < ∞ := by rwa [Measure.map_apply hR hE] at hfin
    have hrect : ((μ.map R).compProd K) (E ×ˢ univ) < ∞ := by
      rw [Measure.compProd_apply_prod hE MeasurableSet.univ]
      simpa using hfin
    let : IsFiniteMeasure (((μ.map R).compProd K).restrict (E ×ˢ univ)) :=
      ⟨by simpa using hrect⟩
    have hi : IntegrableOn (fun x : Y × Z => f x.2) (E ×ˢ univ)
        ((μ.map R).compProd K) :=
      Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun x => hfb x.2)
    calc
      _ = ∫ x in E ×ˢ univ, f x.2 ∂(μ.map R).compProd K := by
        rw [Measure.setIntegral_compProd hE MeasurableSet.univ hi]
        simp only [Measure.restrict_univ]
      _ = ∫ x in R ⁻¹' E, f (H x) ∂μ := by
        rw [← hj, setIntegral_map (f := fun x : Y × Z => f x.2) (hE.prod MeasurableSet.univ)
          (hf.comp measurable_snd).aestronglyMeasurable (hR.aemeasurable.prodMk hH)]
        apply setIntegral_congr_set
        exact .of_forall fun x => by simp
      _ = ∫ x in R ⁻¹' E, g (R x) ∂μ := hchar E hE hpre
      _ = ∫ y in E, g y ∂μ.map R :=
        (setIntegral_map hE hg hR.aemeasurable).symm

end CriticalFK.P206
