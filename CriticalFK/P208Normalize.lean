import CriticalFK.P208LoopMarkov
import Mathlib.Probability.Kernel.Composition.WithDensity

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P208

/-- Normalize a finite observation intensity. At zero mass use a fixed
mark; every use of this dummy mark is multiplied by the original mass. -/
def probabilityKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsFiniteKernel κ] (y₀ : Y) : Kernel X Y where
  toFun x := if κ x univ = 0 then Measure.dirac y₀ else (κ x univ)⁻¹ • κ x
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hzero : MeasurableSet {x | κ x univ = 0} :=
      measurableSet_eq_fun (κ.measurable_coe MeasurableSet.univ) measurable_const
    have he : (fun x => (if κ x univ = 0 then Measure.dirac y₀
        else (κ x univ)⁻¹ • κ x) A) =
        (fun x => if κ x univ = 0 then Measure.dirac y₀ A
          else (κ x univ)⁻¹ * κ x A) := by
      funext x
      split_ifs <;> rfl
    rw [he]
    exact measurable_const.ite hzero
      ((κ.measurable_coe MeasurableSet.univ).inv.mul (κ.measurable_coe hA))

theorem probabilityKernel_apply {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsFiniteKernel κ] (y₀ : Y) (x : X) :
    probabilityKernel κ y₀ x =
      if κ x univ = 0 then Measure.dirac y₀ else (κ x univ)⁻¹ • κ x := rfl

instance probabilityKernel_markov {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsFiniteKernel κ] (y₀ : Y) :
    IsMarkovKernel (probabilityKernel κ y₀) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [probabilityKernel_apply]
  split_ifs with h
  · exact Measure.dirac_apply_of_mem (mem_univ _)
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

/-- The intensity is recovered exactly, including on its zero-mass set. -/
theorem mass_smul_probabilityKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsFiniteKernel κ] (y₀ : Y) (x : X) :
    κ x univ • probabilityKernel κ y₀ x = κ x := by
  rw [probabilityKernel_apply]
  split_ifs with h
  · rw [h, zero_smul]
    exact (Measure.measure_univ_eq_zero.mp h).symm
  · rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

/-- The full counted joint law is the probability observation law with
its local mass as density. This identity precedes any event selection. -/
theorem compProd_probabilityKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsFiniteKernel κ] (y₀ : Y) :
    μ.compProd κ = (μ.compProd (probabilityKernel κ y₀)).withDensity
      (fun x => κ x.1 univ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable fun x : X × Y => κ x.1 univ :=
    (κ.measurable_coe MeasurableSet.univ).comp measurable_fst
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf,
    Measure.lintegral_compProd (hm.mul hf), Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro x
  change (∫⁻ y, f (x, y) ∂κ x) =
    ∫⁻ y, κ x univ * f (x, y) ∂probabilityKernel κ y₀ x
  calc
    _ = ∫⁻ y, f (x, y) ∂(κ x univ • probabilityKernel κ y₀ x) := by
      rw [mass_smul_probabilityKernel]
    _ = κ x univ * ∫⁻ y, f (x, y) ∂probabilityKernel κ y₀ x :=
      lintegral_smul_measure _ _
    _ = _ := (lintegral_const_mul _ (hf.comp (measurable_prodMk_left (x := x)))).symm

end CriticalFK.P208
