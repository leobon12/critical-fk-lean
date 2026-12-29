import CriticalFK.F10SpectralEquation
import CriticalFK.F10NegativeBinomialMoments

/-! Integral formulas for both sides of the actual increment law. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.F10

theorem rawWeight_negative_spectral (j : ℕ) :
    (rawWeight (-(j : ℤ) - 2)).toReal = (1 / 4) * criticalMoment j := by
  have hz : -(j : ℤ) - 2 ≤ -2 := by omega
  rw [rawWeight, if_pos hz]
  have he : (-(-(j : ℤ) - 2) - 2).toNat = j := by omega
  rw [he, ENNReal.toReal_mul, diskCoeff_spectral_formula]
  norm_num

theorem rawWeight_face_spectral {z : ℤ} (hz : -1 ≤ z) :
    (rawWeight z).toReal = (1 / 4) *
      diskAverage (fun u => 1 / (1 + (Real.pi / 2) * u) ^ ((z + 1).toNat + 1)) := by
  have he : rawWeight z = (1 / 4) * ∑' l,
      (nbKernel (z + 1).toNat l : ℝ≥0∞) * diskCoeff l := by
    rw [rawWeight, if_neg (by omega)]
    simp only [coe_nbKernel]
  rw [he, ENNReal.toReal_mul, ENNReal.tsum_toReal_eq
    (fun l => ENNReal.mul_ne_top ENNReal.coe_ne_top (diskCoeff_ne_top l))]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, diskCoeff_spectral_formula]
  rw [(criticalMoment_nb_hasSum (z + 1).toNat).tsum_eq]
  norm_num

theorem rawWeight_nonnegative_spectral (j : ℕ) :
    (rawWeight (j : ℤ)).toReal = (1 / 4) *
      diskAverage (fun u => 1 / (1 + (Real.pi / 2) * u) ^ (j + 2)) := by
  have h := rawWeight_face_spectral (z := (j : ℤ)) (by omega)
  simpa using h

end CriticalFK.F10
