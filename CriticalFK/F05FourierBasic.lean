import CriticalFK.F05Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F05

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, Complex.exp_add, add_mul]

lemma atom_nonneg (p : PMF ℤ) (k : ℤ) : 0 ≤ atom p k := ENNReal.toReal_nonneg

lemma summable_atom (p : PMF ℤ) : Summable (atom p) :=
  ENNReal.summable_toReal (by simp)

lemma tsum_atom (p : PMF ℤ) : ∑' k, atom p k = 1 := by
  simpa [atom] using (ENNReal.tsum_toReal_eq (fun k => p.apply_ne_top k)).symm

lemma norm_atom_phase (p : PMF ℤ) (k : ℤ) (u : ℝ) :
    ‖(atom p k : ℂ) * phase u‖ = atom p k := by
  simp [norm_mul, Real.norm_of_nonneg (atom_nonneg p k)]

lemma summable_characteristic (p : PMF ℤ) (u : ℝ) :
    Summable (fun k : ℤ => (atom p k : ℂ) * phase (u * k)) :=
  (summable_atom p).of_norm_bounded (by intro k; rw [norm_atom_phase])

lemma continuous_characteristic (p : PMF ℤ) : Continuous (characteristic p) := by
  apply continuous_tsum (u := atom p)
  · intro k
    exact continuous_const.mul (continuous_phase.comp (continuous_id.mul continuous_const))
  · exact summable_atom p
  · intro k u
    rw [norm_atom_phase]

lemma norm_characteristic_le_one (p : PMF ℤ) (u : ℝ) : ‖characteristic p u‖ ≤ 1 := by
  calc
    ‖characteristic p u‖ ≤ ∑' k : ℤ, ‖(atom p k : ℂ) * phase (u * k)‖ :=
      norm_tsum_le_tsum_norm (summable_characteristic p u).norm
    _ = 1 := by simp only [norm_atom_phase, tsum_atom]

lemma integrable_truncatedCharacteristic (p : PMF ℤ) (a : ℝ) (d : ℤ) :
    Integrable (truncatedCharacteristic p a d) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact ((continuous_characteristic p).comp (continuous_id.div_const a)).continuousOn
    |>.integrableOn_Icc

lemma integrable_phase_mul {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun u : ℝ => phase (-u * x) * f u) := by
  apply hf.mono ((continuous_phase.comp (continuous_neg.mul continuous_const)).aestronglyMeasurable.mul
    hf.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun u => by simp [norm_mul])

/-- This bound has no dependence on the endpoint. -/
theorem inverseFourier_sub_le {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    ‖inverseFourier f x - inverseFourier g x‖ ≤
      (2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖f u - g u‖ := by
  have hfg : ∫ u : ℝ, phase (-u * x) * f u - phase (-u * x) * g u =
      ∫ u : ℝ, phase (-u * x) * (f u - g u) := by simp only [mul_sub]
  unfold inverseFourier
  rw [← mul_sub, ← integral_sub (integrable_phase_mul hf x) (integrable_phase_mul hg x), hfg,
    norm_mul, norm_inv]
  have hc : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    norm_cast
    exact Real.norm_of_nonneg (by positivity)
  rw [hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖∫ u : ℝ, phase (-u * x) * (f u - g u)‖ ≤
        ∫ u : ℝ, ‖phase (-u * x) * (f u - g u)‖ := norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, ‖f u - g u‖ := by simp only [norm_mul, norm_phase, one_mul]

end CriticalFK.F05
