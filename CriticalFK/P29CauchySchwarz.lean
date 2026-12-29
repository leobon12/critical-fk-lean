import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace CriticalFK.P29

/-- Cauchy--Schwarz with the constant function on a finite measure space. -/
theorem integral_nonneg_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ g x)
    (h2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ (μ univ).toReal * ∫ x, g x ^ 2 ∂μ := by
  have hLp : MemLp g (ENNReal.ofReal 2) μ := by
    simpa using (memLp_two_iff_integrable_sq hg).mpr h2
  have h1 : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
      Real.HolderConjugate 2 2) hpos (Eventually.of_forall fun _ => zero_le_one) hLp h1
  have hh : ∫ x, g x ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) * Real.sqrt (μ univ).toReal := by
    simpa [Real.sqrt_eq_rpow, Measure.real_def] using hCS
  calc
    _ ≤ (Real.sqrt (∫ x, g x ^ 2 ∂μ) * Real.sqrt (μ univ).toReal) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg_of_ae hpos) hh 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt ENNReal.toReal_nonneg]
      ring

end CriticalFK.P29
