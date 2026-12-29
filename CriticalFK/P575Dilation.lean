import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A finite stationary law cannot support a nontrivial expanding scalar. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace CriticalFK.P575

/-- Use the bounded, strictly decreasing transform `(x + 1)⁻¹`; no moment
assumption on `f`, and no exclusion of either extended endpoint, is needed. -/
theorem stationary_dilation_zero_or_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) (hT : Measurable T)
    (hμ : μ.map T = μ) (f : X → ℝ≥0∞) (hf : Measurable f)
    (R : ℝ≥0∞) (hR : 1 < R)
    (hd : ∀ᵐ x ∂μ, f (T x) = R * f x) :
    ∀ᵐ x ∂μ, f x = 0 ∨ f x = ∞ := by
  let u : X → ℝ≥0∞ := fun x => (f x + 1)⁻¹
  have hu : Measurable u := (hf.add measurable_const).inv
  have hub : ∀ x, u x ≤ 1 := by
    intro x
    simpa only [inv_one] using
      (ENNReal.inv_le_inv.mpr (le_add_self : (1 : ℝ≥0∞) ≤ f x + 1))
  have hfin : (∫⁻ x, u (T x) ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ)
    · simp
    · exact lintegral_mono fun x => hub (T x)
  have heq : (∫⁻ x, u (T x) ∂μ) = ∫⁻ x, u x ∂μ := by
    rw [← lintegral_map hu hT, hμ]
  have hle : (fun x => u (T x)) ≤ᵐ[μ] u := by
    filter_upwards [hd] with x hx
    apply ENNReal.inv_le_inv.mpr
    apply add_le_add_left
    rw [hx]
    simpa only [one_mul] using mul_le_mul_left hR.le (f x)
  have ha := ae_eq_of_ae_le_of_lintegral_le hle hfin hu.aemeasurable heq.ge
  filter_upwards [hd, ha] with x hd hx
  have hx' : f (T x) + 1 = f x + 1 := by
    simpa only [u, inv_inv] using congrArg (fun z : ℝ≥0∞ => z⁻¹) hx
  have hfixed : R * f x = f x := by
    rw [hd] at hx'
    exact (ENNReal.add_left_inj (by simp)).mp hx'
  by_cases h0 : f x = 0
  · exact Or.inl h0
  by_cases htop : f x = ∞
  · exact Or.inr htop
  have : R = 1 := (ENNReal.mul_left_inj h0 htop).mp (by simpa using hfixed)
  exact (hR.ne' this).elim

end CriticalFK.P575
