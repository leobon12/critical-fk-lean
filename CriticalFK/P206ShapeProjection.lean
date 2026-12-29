import CriticalFK.P206InteriorShapes
import CriticalFK.P206KernelReadout
import CriticalFK.P204Kernels

/-! Forgetting the parent of the observed arc commutes with adding the
independent outer-loop intensity and with restricting shape windows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

theorem conditional_product_readout
    {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [SFinite μ]
    (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel A C) [IsSFiniteKernel η]
    (θ : Kernel A D) [IsSFiniteKernel θ]
    (g : C → D) (hg : Measurable g)
    (he : (μ.compProd η).map (fun x => (x.1, g x.2)) = μ.compProd θ) :
    (μ.compProd (κ.prod η)).map (fun x => (x.1, (x.2.1, g x.2.2))) =
      μ.compProd (κ.prod θ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let I : A × D → ℝ≥0∞ := fun x => ∫⁻ b, f (x.1, (b, x.2)) ∂κ x.1
  have hI : Measurable I :=
    (hf.comp (measurable_fst.fst.prodMk
      (measurable_snd.prodMk measurable_fst.snd))).lintegral_kernel_prod_right'
      (κ := κ.comap Prod.fst measurable_fst)
  have reorder {Z : Type} [MeasurableSpace Z]
      (K : Kernel A Z) [IsSFiniteKernel K] (v : Z → D) (hv : Measurable v) :
      (∫⁻ x, f (x.1, (x.2.1, v x.2.2)) ∂μ.compProd (κ.prod K)) =
        ∫⁻ x, I (x.1, v x.2) ∂μ.compProd K := by
    have hm : Measurable (fun x : A × (B × Z) => f (x.1, (x.2.1, v x.2.2))) :=
      hf.comp (measurable_fst.prodMk
        (measurable_snd.fst.prodMk (hv.comp measurable_snd.snd)))
    have hn : Measurable (fun x : A × Z => I (x.1, v x.2)) :=
      hI.comp (measurable_fst.prodMk (hv.comp measurable_snd))
    rw [Measure.lintegral_compProd hm, Measure.lintegral_compProd hn]
    apply lintegral_congr
    intro a
    rw [Kernel.prod_apply]
    exact lintegral_prod_symm' _ (hf.comp (measurable_const.prodMk
      (measurable_fst.prodMk (hv.comp measurable_snd))))
  have hm : Measurable (fun x : A × (B × C) => (x.1, (x.2.1, g x.2.2))) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (hg.comp measurable_snd.snd))
  have hn : Measurable (fun x : A × C => (x.1, g x.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  rw [lintegral_map hf hm, reorder η g hg]
  have hh := lintegral_map (μ := μ.compProd η) hI hn
  rw [he] at hh
  rw [← hh]
  exact (reorder θ id measurable_id).symm

theorem double_shape_map (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) :
    (doubleLaw p q B).map (fun x => (x.1, (x.outer, x.observed))) =
      twoObservationLaw p q B := by
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  let := (hL q B hball).2.1.1
  apply conditional_product_readout auxiliaryLaw (loopIntensity p)
    (markedArcIntensity q B) (arcIntensity q B) Prod.snd measurable_snd
  rw [(hL q B hball).2.2.2.1.2, Measure.map_map
    (measurable_fst.prodMk measurable_snd.snd)
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)),
    (hL q B hball).2.1.2]
  rfl

theorem double_shape_restrict_map (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    {E : Set S10.Wall} {F : Set ArcData} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ((doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F}).map
      (fun x => (x.1, (x.outer, x.observed))) =
      auxiliaryLaw.compProd
        (((loopIntensity p).restrict hE).prod ((arcIntensity q B).restrict hF)) := by
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.1.1
  have he : (((loopIntensity p).restrict hE).prod ((arcIntensity q B).restrict hF)) =
      ((loopIntensity p).prod (arcIntensity q B)).restrict (hE.prod hF) := by
    ext J : 1
    simp only [Kernel.prod_apply, Kernel.restrict_apply, Measure.prod_restrict]
  rw [he, P204.compProd_restrict_target auxiliaryLaw _ (hE.prod hF)]
  have hm : Measurable (fun x : DoubleSample => (x.1, (x.outer, x.observed))) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have hh := Measure.restrict_map hm
    (measurable_snd (hE.prod hF)) (μ := doubleLaw p q B)
  rw [double_shape_map hB hL p q B hball] at hh
  exact hh.symm

end CriticalFK.P206
