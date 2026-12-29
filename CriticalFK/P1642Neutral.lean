import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Prod

/-! P1642: independent extra data in the past keep the conditional law of the embedded part. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace CriticalFK.P1642

theorem neutral_prod {Ω B A A' T E : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSpace A'] [MeasurableSpace T] [MeasurableSpace E] (P : Measure Ω) (Q : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {a : Ω → A} (ha : Measurable a) {e : Ω → E}
    (he : AEMeasurable e P) {t : A → T} (ht : Measurable t) (q : Kernel T E) [IsMarkovKernel q]
    (h : P.map (fun ω => (a ω,e ω)) = P.map a ⊗ₘ q.comap t ht) {G : A × B → A'} (hG : Measurable G)
    {t' : A' → T} (ht' : Measurable t') (hGt : ∀ x b, t' (G (x,b)) = t x) :
    (P.prod Q).map (fun ω => (G (a ω.1,ω.2),e ω.1)) =
      (P.prod Q).map (fun ω => G (a ω.1,ω.2)) ⊗ₘ q.comap t' ht' := by
  have hae : AEMeasurable (fun ω => (a ω,e ω)) P := ha.aemeasurable.prodMk he
  have hGa : Measurable fun ω : Ω × B => G (a ω.1,ω.2) :=
    hG.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hL : AEMeasurable (fun ω : Ω × B => (G (a ω.1,ω.2),e ω.1)) (P.prod Q) :=
    hGa.aemeasurable.prodMk (he.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have : IsProbabilityMeasure ((P.prod Q).map fun ω => G (a ω.1,ω.2)) :=
    (Measure.isProbabilityMeasure_map_iff hGa.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hin : Measurable fun x : A' => ∫⁻ y, f (x,y) ∂q.comap t' ht' x := hf.lintegral_kernel_prod_right'
  rw [lintegral_map' hf.aemeasurable hL,Measure.lintegral_compProd hf,lintegral_map hin hGa]
  refine (lintegral_prod_symm _ (hf.comp_aemeasurable hL)).trans
    (Eq.trans ?_ (lintegral_prod_symm _ (hin.comp hGa).aemeasurable).symm)
  refine lintegral_congr fun b => ?_
  have hb : Measurable fun x : A × E => f (G (x.1,b),x.2) :=
    hf.comp ((hG.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
  have h1 := lintegral_map' hb.aemeasurable hae
  have hb2 : Measurable fun x : A => ∫⁻ y, f (G (x,b),y) ∂q.comap t ht x := hb.lintegral_kernel_prod_right'
  refine h1.symm.trans ?_
  rw [h,Measure.lintegral_compProd hb,lintegral_map hb2 ha]
  refine lintegral_congr fun ω => ?_
  simp only [Kernel.comap_apply,Function.comp_apply,hGt]

end CriticalFK.P1642
