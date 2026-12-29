import CriticalFK.F10SpectralMass
import CriticalFK.F10MomentPositivity
import CriticalFK.F10SpectralAsymptotic

/-! The nonnegative normalized spectral coefficient candidate. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

def spectralCoeff (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (criticalMoment n)

theorem spectralCoeff_toReal (n : ℕ) : (spectralCoeff n).toReal = criticalMoment n :=
  ENNReal.toReal_ofReal (criticalMoment_nonneg n)

theorem spectralCoeff_zero : spectralCoeff 0 = 1 := by
  simp [spectralCoeff, criticalMoment_zero]

theorem spectralCoeff_sum : (∑' n, spectralCoeff n) = 2 := by
  unfold spectralCoeff
  rw [← ENNReal.ofReal_tsum_of_nonneg criticalMoment_nonneg
    criticalMoment_hasSum.summable, criticalMoment_hasSum.tsum_eq]
  norm_num

theorem spectralCoeff_identification_of_prefixed
    (h : diskStep spectralCoeff ≤ spectralCoeff) : spectralCoeff = diskCoeff :=
  diskCoeff_unique_normalized h spectralCoeff_sum

end CriticalFK.F10
