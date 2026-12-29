import CriticalFK.P51Sampling
import IGBlueprint.Lib.AeFactor

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

theorem measurableSet_eq_finiteMeasures {X E : Type} [MeasurableSpace X]
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    {M N : X → Measure E} (hM : Measurable M) (hN : Measurable N)
    [∀ x, IsFiniteMeasure (M x)] : MeasurableSet {x | M x = N x} := by
  have he : {x | M x = N x} = ⋂ s : Finset ℕ,
      {x | M x (Lib.AeFactor.piGen E s) = N x (Lib.AeFactor.piGen E s)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h s => congrArg (fun μ : Measure E => μ (Lib.AeFactor.piGen E s)) h, Lib.AeFactor.ext_piGen⟩
  rw [he]
  exact MeasurableSet.iInter fun s => measurableSet_eq_fun
    ((Measure.measurable_coe (Lib.AeFactor.measurableSet_piGen s)).comp hM)
    ((Measure.measurable_coe (Lib.AeFactor.measurableSet_piGen s)).comp hN)

theorem ae_eq_prod_of_fibers {X T E : Type} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    {P : Measure X} {Q : Measure T} [SFinite P] [SFinite Q]
    {M N : X × T → Measure E} (hM : Measurable M) (hN : Measurable N)
    [∀ x, IsFiniteMeasure (M x)] (he : ∀ t, ∀ᵐ x ∂P, M (x,t) = N (x,t)) :
    M =ᵐ[P.prod Q] N := by
  have hm := measurableSet_eq_finiteMeasures hM hN
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact (Measure.ae_ae_comm hm).mpr (ae_of_all Q he)

theorem measurable_translatedArea {M : ShapeSample → Measure ℂ}
    (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1) :
    Measurable (fun x : ShapeSample × ℝ => translateArea x.2 (M x.1)) := by
  let κ : Kernel (ShapeSample × ℝ) ℂ := ⟨fun x => M x.1, hm.comp measurable_fst⟩
  letI : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun x => h1 x.1⟩
  let f : (ShapeSample × ℝ) × ℂ → ℂ := fun x => (Real.exp x.1.2 : ℂ) * x.2
  have hf : Measurable f :=
    (Complex.measurable_ofReal.comp measurable_fst.snd.exp).mul measurable_snd
  convert (((Kernel.deterministic (id : ShapeSample × ℝ → ShapeSample × ℝ)
    measurable_id) ×ₖ κ).map f).measurable using 1
  funext x
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

theorem translatedArea_le_one {M : ShapeSample → Measure ℂ}
    (h1 : ∀ x, M x univ ≤ 1) (x : ShapeSample × ℝ) :
    translateArea x.2 (M x.1) univ ≤ 1 := by
  have hm : Measurable (fun z : ℂ => (Real.exp x.2 : ℂ) * z) := measurable_const.mul measurable_id
  rw [translateArea, Measure.map_apply hm
    MeasurableSet.univ, preimage_univ]
  exact h1 x.1

end CriticalFK.P51
