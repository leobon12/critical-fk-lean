import CriticalFK.P1966Law

/-! P1966: general step. A reading F which is independent of k under one law of k is so for every law with fewer null sets, seen through any g. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1966

variable {W K A V : Type} [MeasurableSpace W] [MeasurableSpace K] [MeasurableSpace A] [MeasurableSpace V]

theorem fibre_law [MeasurableSpace.CountablyGenerated V] {ν : Measure K} [IsFiniteMeasure ν] {q : Kernel K A} [IsMarkovKernel q] {F : K × A → V}
    (mF : Measurable F) {H : Measure V} [IsProbabilityMeasure H] (h : (ν ⊗ₘ q).map (fun y => (y.1,F y)) = ν.prod H) :
    ∀ᵐ k ∂ν, (q k).map (fun j => F (k,j)) = H := by
  let L : Kernel K V := (Kernel.deterministic id measurable_id ×ₖ q).map F
  have iL : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ mF
  have eL : ∀ k, L k = (q k).map (fun j => F (k,j)) := fun k => by
    rw [Kernel.map_apply _ mF, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Measure.map_map mF measurable_prodMk_left]
    rfl
  have e : ν ⊗ₘ L = ν ⊗ₘ Kernel.const _ H := by
    rw [Measure.compProd_const, ← h]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m3 : Measurable fun y : K × A => (y.1,F y) := measurable_fst.prodMk mF
    rw [Measure.lintegral_compProd hf, lintegral_map hf m3, Measure.lintegral_compProd (f := fun y : K × A => f (y.1,F y)) (hf.comp m3)]
    refine lintegral_congr fun k => ?_
    rw [eL]
    exact lintegral_map (f := fun v => f (k,v)) (hf.comp measurable_prodMk_left) (mF.comp measurable_prodMk_left)
  exact (ae_markov e).mono fun k hk => (eL k).symm.trans hk

theorem pulled_law [MeasurableSpace.CountablyGenerated V] {ν : Measure K} [IsFiniteMeasure ν] {q : Kernel K A} [IsMarkovKernel q] {F : K × A → V}
    (mF : Measurable F) {H : Measure V} [IsProbabilityMeasure H] (h : (ν ⊗ₘ q).map (fun y => (y.1,F y)) = ν.prod H)
    {ρ : Measure W} [SFinite ρ] {g : W → K} (mg : Measurable g) (ac : ρ.map g ≪ ν) :
    (ρ ⊗ₘ q.comap g mg).map (fun y => (y.1,F (g y.1,y.2))) = ρ.prod H := by
  have hF : ∀ᵐ w ∂ρ, (q (g w)).map (fun j => F (g w,j)) = H :=
    ae_of_ae_map (p := fun k => (q k).map (fun j => F (k,j)) = H) mg.aemeasurable (ac.ae_le (fibre_law mF h))
  have m4 : Measurable fun y : W × A => (y.1,F (g y.1,y.2)) := measurable_fst.prodMk (mF.comp ((mg.comp measurable_fst).prodMk measurable_snd))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf m4, Measure.lintegral_compProd (f := fun y : W × A => f (y.1,F (g y.1,y.2))) (hf.comp m4), lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr_ae (hF.mono fun w hw => ?_)
  dsimp only
  conv_rhs => rw [← hw]
  exact (lintegral_map (f := fun v => f (w,v)) (hf.comp measurable_prodMk_left) (mF.comp measurable_prodMk_left)).symm

theorem pulled_ae {ν : Measure K} [IsFiniteMeasure ν] {q : Kernel K A} [IsMarkovKernel q] {ρ : Measure W} [SFinite ρ] {g : W → K} (mg : Measurable g)
    (ac : ρ.map g ≪ ν) {p : K × A → Prop} (h : ∀ᵐ y ∂ν ⊗ₘ q, p y) : ∀ᵐ y ∂ρ ⊗ₘ q.comap g mg, p (g y.1,y.2) := by
  have m : Measurable fun y : W × A => (g y.1,y.2) := (mg.comp measurable_fst).prodMk measurable_snd
  refine ae_of_ae_map (p := p) m.aemeasurable ?_
  rw [compProd_push mg]
  exact (ac.compProd_left _).ae_le h

end CriticalFK.P1966
