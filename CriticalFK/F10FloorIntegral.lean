import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-! Exact integral representation of sums by constant values on lattice cells. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem floor_map_positive_volume :
    Measure.map (Nat.floor : ℝ → ℕ) (volume.restrict (Ioi 0)) = Measure.count := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply Nat.measurable_floor (measurableSet_singleton n),
    Measure.restrict_apply (Nat.measurable_floor (measurableSet_singleton n))]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.preimage_floor_zero]
    have heq : Iio (1 : ℝ) ∩ Ioi 0 = Ioo 0 1 := by ext x; simp; tauto
    rw [heq]
    simp
  · rw [Nat.preimage_floor_of_ne_zero hn]
    have heq : Ico (n : ℝ) (n + 1) ∩ Ioi 0 = Ico (n : ℝ) (n + 1) := by
      apply inter_eq_left.mpr
      intro x hx
      exact lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero hn) hx.1
    rw [heq]
    simp

theorem integral_floor_eq_tsum (f : ℕ → ℝ) (hf : Summable f) :
    (∫ t in Ioi (0 : ℝ), f ⌊t⌋₊) = ∑' n, f n := by
  have hmeas : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  rw [← integral_map_of_stronglyMeasurable Nat.measurable_floor hmeas,
    floor_map_positive_volume]
  have hi : Integrable f Measure.count := integrable_count_iff.mpr hf.norm
  simpa [measureReal_def] using integral_countable hi

theorem integral_floor_scaled_eq_tsum (f : ℕ → ℝ) (hf : Summable f)
    {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), f ⌊a * t⌋₊) = a⁻¹ * ∑' n, f n := by
  rw [integral_comp_mul_left_Ioi (fun t : ℝ => f ⌊t⌋₊) 0 ha]
  simp only [mul_zero, smul_eq_mul, integral_floor_eq_tsum f hf]

end CriticalFK.F10
