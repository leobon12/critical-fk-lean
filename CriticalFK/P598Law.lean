import CriticalFK.P598Reading
import CriticalFK.P599Choice

/-! `choiceLaw` as one product of kernels, and how an iterated almost sure statement passes to it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P598
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- Input, pool, library, chart: almost surely one after the other, hence almost surely together. -/
theorem choice_ae {g : ReadChart} {x : RawSurfaceData Ω} [SFinite (surfaceLaw g x)] {U : Window}
    (κ : Kernel FieldInput Seeds) [IsMarkovKernel κ] (D : ChartChoice U) [IsMarkovKernel D.library]
    [IsMarkovKernel D.choose] (hφ : AEMeasurable (fieldInput x) (surfaceLaw g x))
    {A : Set (ChoiceSample Ω D.Lib)} (hA : MeasurableSet A)
    (h : ∀ᵐ s ∂surfaceLaw g x, ∀ᵐ p ∂κ (fieldInput x s), ∀ᵐ l ∂D.library (poolData g x U s p),
      ∀ᵐ e ∂D.choose ((fieldInput x s,p),l), (((s,p,l),e) : ChoiceSample Ω D.Lib) ∈ A) :
    ∀ᵐ w ∂choiceLaw g x κ D, w ∈ A := by
  let libK : Kernel (FieldInput × Seeds) D.Lib := D.library.comap (fun q => (P599.localData g U q.1,q.2))
    (((P599.localData_measurable g U).comp measurable_fst).prodMk measurable_snd)
  let M : Kernel (FieldInput × Seeds) (D.Lib × (LocalChartType × MosaicMarks)) := libK ⊗ₖ D.choose
  let all : Kernel FieldInput (Seeds × (D.Lib × (LocalChartType × MosaicMarks))) := κ ⊗ₖ M
  let F : (Ω × S10.WallSample) × (Seeds × (D.Lib × (LocalChartType × MosaicMarks))) →
      ChoiceSample Ω D.Lib := fun t => ((t.1,t.2.1,t.2.2.1),t.2.2.2)
  have hF : Measurable F := by fun_prop
  have h1 : ∀ s, ((κ (fieldInput x s)).bind fun p => (D.library (poolData g x U s p)).bind fun l =>
      (D.choose ((fieldInput x s,p),l)).map fun e => (((s,p,l),e) : ChoiceSample Ω D.Lib)) =
      (all (fieldInput x s)).map fun r => F (s,r) := fun s => by
    have h2 : ∀ p, ((D.library (poolData g x U s p)).bind fun l =>
        (D.choose ((fieldInput x s,p),l)).map fun e => (((s,p,l),e) : ChoiceSample Ω D.Lib)) =
        (M.sectR (fieldInput x s) p).map fun r => F (s,p,r) := fun p => by
      have h3 := P599.bind_map_pair (libK (fieldInput x s,p)) (D.choose.sectR (fieldInput x s,p))
        (f := fun r => F (s,p,r)) (by fun_prop)
      rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR, ← h3]; rfl
    simp only [h2]
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    exact P599.bind_map_pair (κ (fieldInput x s)) (M.sectR (fieldInput x s)) (f := fun r => F (s,r))
      (by fun_prop)
  have h4 : choiceLaw g x κ D = (surfaceLaw g x ⊗ₘ all.comap (hφ.mk _) hφ.measurable_mk).map F := by
    unfold choiceLaw
    simp only [h1]
    rw [← P599.bind_map_pair _ _ hF]
    refine Measure.bind_congr_right ?_
    filter_upwards [hφ.ae_eq_mk] with s hs
    rw [Kernel.comap_apply, ← hs]
  rw [h4]
  refine (ae_map_iff hF.aemeasurable hA).2 (Measure.ae_compProd_of_ae_ae (hF hA) ?_)
  filter_upwards [h,hφ.ae_eq_mk] with s h5 h6
  rw [Kernel.comap_apply, ← h6]
  change ∀ᵐ r ∂(κ ⊗ₖ M) (fieldInput x s), F (s,r) ∈ A
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  have hA1 : MeasurableSet {r | F (s,r) ∈ A} := (by fun_prop : Measurable fun r => F (s,r)) hA
  refine Measure.ae_compProd_of_ae_ae hA1 (h5.mono fun p h7 => ?_)
  rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR]
  refine Measure.ae_compProd_of_ae_ae
    ((by fun_prop : Measurable fun r : D.Lib × (LocalChartType × MosaicMarks) => F (s,(p,r))) hA) ?_
  exact h7

end CriticalFK.P598
#print axioms CriticalFK.P598.choice_ae
