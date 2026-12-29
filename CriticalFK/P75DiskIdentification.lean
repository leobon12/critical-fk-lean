import CriticalFK.P75FixedPointMass
import CriticalFK.P75NormalizedRecursion
import CriticalFK.S03StatementsIdentification

noncomputable section
open scoped ENNReal
namespace CriticalFK.P75

/-- Finite nonnegative solutions of the critical recursion are automatically
normalized. Consequently the actual occurrence partition sum is the least
finite-depth solution; no second disk model is assumed. -/
theorem F10_diskCoeff_identification_of (hr : CriticalFK.S03.E3_3) :
    CriticalFK.S03.F10_diskCoeff_identification := by
  have he := finite_fixed_unique (normalizedPartition_fixed hr)
    (normalizedPartition_ne_top hr)
  intro p
  rw [← he]
  exact normalizedPartition_eq p

theorem f_eq_diskCoeff_toReal (hr : CriticalFK.S03.E3_3) (p : ℕ) :
    CriticalFK.S03.f p = (CriticalFK.F10.diskCoeff p).toReal := by
  rw [F10_diskCoeff_identification_of hr p, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zpow_nonneg cStar_pos.le _)]
  rfl

theorem normalizedPartition_sum (hr : CriticalFK.S03.E3_3) :
    (∑' p, normalizedPartition p) = 2 :=
  finite_fixed_mass (normalizedPartition_fixed hr) (normalizedPartition_ne_top hr)

theorem actual_f_le_two (hr : CriticalFK.S03.E3_3) (p : ℕ) :
    CriticalFK.S03.f p ≤ 2 := by
  rw [f_eq_diskCoeff_toReal hr p]
  have hh := ENNReal.le_tsum (f := CriticalFK.F10.diskCoeff) p
  rw [CriticalFK.F10.diskCoeff_sum] at hh
  have ht := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hh
  simpa using ht

end CriticalFK.P75
