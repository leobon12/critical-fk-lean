import CriticalFK.P208LoopBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P208

/-- A mass cutoff on a kernel is restriction of its actual joint law.
The restricting event reads the source coordinate only. -/
theorem compProd_capKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] (n : ℕ) :
    μ.compProd (capKernel κ n) =
      (μ.compProd κ).restrict {x | κ x.1 univ ≤ n} := by
  have hm : MeasurableSet {x : X × Y | κ x.1 univ ≤ n} :=
    measurableSet_le ((κ.measurable_coe .univ).comp measurable_fst) measurable_const
  ext E hE
  rw [Measure.restrict_apply hE, Measure.compProd_apply hE,
    Measure.compProd_apply (hE.inter hm)]
  apply lintegral_congr
  intro x
  rw [capKernel_apply]
  by_cases hx : κ x univ ≤ n
  · rw [if_pos hx]
    congr 1
    ext y
    simp [hx]
  · rw [if_neg hx]
    have he : Prod.mk x ⁻¹' (E ∩ {x | κ x.1 univ ≤ n}) = ∅ := by
      ext y
      simp [hx]
    rw [he, measure_empty]
    rfl

/-- Finite expected total count implies finite conditional count almost
everywhere, including under the counted joint law. -/
theorem ae_finite_kernel_mass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ]
    [IsFiniteMeasure (μ.compProd κ)] :
    ∀ᵐ x ∂μ.compProd κ, κ x.1 univ < ∞ := by
  apply ae_compProd_fst_of_ae (μ := μ) κ (P := fun x : X => κ x univ < ∞)
  apply ae_lt_top (κ.measurable_coe .univ)
  have he : ∫⁻ x, κ x univ ∂μ = (μ.compProd κ) univ := by
    rw [Measure.compProd_apply .univ]
    rfl
  rw [he]
  exact measure_ne_top _ _

/-- Removing the cutoff preserves every integrable observable. This uses
finite expected count, not a uniform bound on the intensity. -/
theorem integral_capKernel_tendsto {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ]
    [IsFiniteMeasure (μ.compProd κ)] {f : X × Y → E}
    (hf : Integrable f (μ.compProd κ)) :
    Tendsto (fun n => ∫ x, f x ∂μ.compProd (capKernel κ n)) atTop
      (𝓝 (∫ x, f x ∂μ.compProd κ)) := by
  let A : ℕ → Set (X × Y) := fun n => {x | κ x.1 univ ≤ n}
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le ((κ.measurable_coe .univ).comp measurable_fst) measurable_const
  have he : ∀ n, (∫ x, f x ∂μ.compProd (capKernel κ n)) =
      ∫ x, (A n).indicator f x ∂μ.compProd κ := fun n => by
    rw [compProd_capKernel, integral_indicator (hA n)]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => hf.aestronglyMeasurable.indicator (hA n)) hf.norm
    (fun n => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) ?_
  filter_upwards [ae_finite_kernel_mass μ κ] with x hx
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hx.ne
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxn : x ∈ A n := hN.le.trans (show (N : ℝ≥0∞) ≤ n by exact_mod_cast hn)
  exact (indicator_of_mem hxn f).symm

end CriticalFK.P208
