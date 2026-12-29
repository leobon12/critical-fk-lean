import CriticalFK.P206LocalProduct
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import Mathlib.Probability.Kernel.Composition.Comp

/-! A local version of an intensity can be chosen s-finite. This is needed
because the locality clauses supply kernels without an s-finiteness class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P206

/-- Average the original s-finite intensity over the conditional sample.
On almost every record this recovers any supplied local version, without
an s-finiteness assumption on that supplied version. -/
theorem local_intensity_sfinite_version
    {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    (μ : Measure X) [SigmaFinite μ] (R : X → Y) (hR : Measurable R)
    [SFinite (μ.map R)]
    (D : Kernel Y X) [IsMarkovKernel D]
    (hD : μ.map (fun x => (R x, x)) = (μ.map R).compProd D)
    (κ : Kernel X Z) [IsSFiniteKernel κ]
    (θ : Kernel Y Z) (hκ : ∀ᵐ x ∂μ, κ x = θ (R x)) :
    (∀ᵐ y ∂μ.map R, (κ ∘ₖ D) y = θ y) ∧
      ∀ᵐ x ∂μ, κ x = (κ ∘ₖ D) (R x) := by
  let : MeasurableEq (Y × X) := ⟨by
    have hm := (measurableSet_eq_fun
      (measurable_fst.fst : Measurable fun p : (Y × X) × (Y × X) => p.1.1)
      measurable_snd.fst).inter
        (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)
    simpa only [Set.diagonal, Prod.ext_iff, Set.ofPred_and] using hm⟩
  have hpair : ∀ᵐ y ∂μ.map (fun x => (R x, x)), κ y.2 = θ y.1 :=
    IGBlueprint.Lib.N22_1.ae_map_pred_source_sigmaFinite
      (hR.prodMk measurable_id) hκ
  rw [hD] at hpair
  have hfib := Measure.ae_ae_of_ae_compProd hpair
  have heq : ∀ᵐ y ∂μ.map R, (κ ∘ₖ D) y = θ y := by
    filter_upwards [hfib] with y hy
    apply Measure.ext
    intro E hE
    rw [Kernel.comp_apply' _ _ _ hE]
    calc
      _ = ∫⁻ _ : X, θ y E ∂D y :=
        lintegral_congr_ae (hy.mono fun x hx => congrArg (fun m => m E) hx)
      _ = θ y E := by simp
  refine ⟨heq, ?_⟩
  filter_upwards [hκ, ae_of_ae_map hR.aemeasurable heq] with x hx he
  exact hx.trans he.symm

/-- The conditional sample kernel survives a local intensity even if
the originally supplied local kernel has no global finiteness class. -/
theorem local_intensity_joint_of_local_version
    {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    (μ : Measure X) [SigmaFinite μ] (R : X → Y) (hR : Measurable R)
    [SFinite (μ.map R)]
    (D : Kernel Y X) [IsMarkovKernel D]
    (hD : μ.map (fun x => (R x, x)) = (μ.map R).compProd D)
    (κ : Kernel X Z) [IsSFiniteKernel κ]
    (θ : Kernel Y Z) (hκ : ∀ᵐ x ∂μ, κ x = θ (R x)) :
    (μ.compProd κ).map (fun x => ((R x.1, x.2), x.1)) =
      ((μ.map R).compProd (κ ∘ₖ D)).compProd
        (D.comap Prod.fst measurable_fst) :=
  local_intensity_joint μ R hR D hD κ (κ ∘ₖ D)
    (local_intensity_sfinite_version μ R hR D hD κ θ hκ).2

end CriticalFK.P206
