import CriticalFK.F10Normalization
import CriticalFK.F10FiniteMass
import CriticalFK.F10LargeMove
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.IntegralCharFun

/-! Fourier control of lattice point masses, with the actual normalized word law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CriticalFK.F10

def rawPMF : PMF ℤ := ⟨rawWeight, by
  rw [← rawWeight_sum]
  exact ENNReal.summable.hasSum⟩

def rawWordPMF (n : ℕ) : PMF (Fin n → ℤ) := ⟨wordWeight rawWeight, by
  rw [← wordWeight_sum rawWeight rawWeight_sum n]
  exact ENNReal.summable.hasSum⟩

def displacementPMF (n : ℕ) : PMF ℤ := (rawWordPMF n).map (fun v => partialSum v n)

theorem displacementPMF_apply (n : ℕ) (y : ℤ) :
    displacementPMF n y = wordMass rawWeight n (fun v => partialSum v n = y) := by
  classical
  simp only [displacementPMF, PMF.map_apply, wordMass]
  apply tsum_congr
  intro v
  simp only [rawWordPMF, eq_comm]
  split_ifs <;> rfl

def latticeLaw (p : PMF ℤ) : Measure ℝ := p.toMeasure.map (fun z : ℤ => (z : ℝ))

instance latticeLaw_isFinite (p : PMF ℤ) : IsFiniteMeasure (latticeLaw p) := by
  unfold latticeLaw
  infer_instance

theorem sinc_pi_int (z : ℤ) : Real.sinc (Real.pi * (z : ℝ)) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [if_neg hz, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hz)),
      mul_comm, Real.sin_int_mul_pi, zero_div]

theorem shifted_lattice_sinc_integral (p : PMF ℤ) (y : ℤ) :
    (∫ x : ℝ, Real.sinc (Real.pi * x) ∂((latticeLaw p).map (fun x => x - (y : ℝ)))) =
      (p y).toReal := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  unfold latticeLaw
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have heq : (fun z : ℤ => Real.sinc (Real.pi * ((z : ℝ) - (y : ℝ)))) =
      ({y} : Set ℤ).indicator (fun _ => (1 : ℝ)) := by
    funext z
    rw [← Int.cast_sub, sinc_pi_int]
    simp [Set.indicator, sub_eq_zero]
  rw [heq]
  have hi := integral_indicator_one (μ := p.toMeasure) (measurableSet_singleton y)
  change (∫ z, ({y} : Set ℤ).indicator (1 : ℤ → ℝ) z ∂p.toMeasure) = _
  rw [hi]
  rw [measureReal_def, p.toMeasure_apply_singleton y (measurableSet_singleton _)]

theorem lattice_fourier_inversion (p : PMF ℤ) (y : ℤ) :
    (∫ t in (-Real.pi)..Real.pi,
      charFun ((latticeLaw p).map (fun x => x - (y : ℝ))) t) =
      2 * (Real.pi : ℂ) * ((p y).toReal : ℂ) := by
  rw [integral_charFun_Icc Real.pi_pos, shifted_lattice_sinc_integral]

theorem lattice_pointMass_le_fourier (p : PMF ℤ) (y : ℤ) :
    (p y).toReal ≤ (1 / (2 * Real.pi)) *
      ∫ t in (-Real.pi)..Real.pi, ‖charFun (latticeLaw p) t‖ := by
  have hn : ∀ t : ℝ,
      ‖charFun ((latticeLaw p).map (fun x => x - (y : ℝ))) t‖ =
        ‖charFun (latticeLaw p) t‖ := by
    intro t
    simp only [sub_eq_add_neg, charFun_map_add_const, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume)
    (f := charFun ((latticeLaw p).map (fun x => x - (y : ℝ))))
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
  rw [lattice_fourier_inversion] at h
  simp only [hn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_nonneg ENNReal.toReal_nonneg] at h
  norm_num at h
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
  nlinarith

theorem displacement_pointMass_le_fourier (n : ℕ) (y : ℤ) :
    (wordMass rawWeight n (fun v => partialSum v n = y)).toReal ≤
      (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi,
        ‖charFun (latticeLaw (displacementPMF n)) t‖ := by
  rw [← displacementPMF_apply]
  exact lattice_pointMass_le_fourier _ _

end CriticalFK.F10
