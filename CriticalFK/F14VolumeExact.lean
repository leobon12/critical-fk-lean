import CriticalFK.F14PointedHarmonic

namespace CriticalFK.F14
open Filter
open scoped Topology ENNReal

theorem mean_volume_exact (p : ℕ) :
    (diskMeanVolume p).toReal = 2 / criticalF p - p - 2 :=
  mean_volume_real_of_pointed pointedPartition_exact p

theorem mean_volume_asymptotic :
    Tendsto (fun p : ℕ => (diskMeanVolume p).toReal /
      (criticalC ^ 2 / (4 * criticalF p))) atTop (𝓝 1) :=
  mean_volume_asymptotic_of_pointed pointedPartition_exact criticalF_asymptotic

theorem mean_volume_pointed_identity (p : ℕ) :
    diskMeanVolume p + ((p : ℝ≥0∞) + 2) = 2 * vertexPotential p := by
  have h := mean_pointed_balance p
  rw [diskMass_sum p (ne_of_lt (partition_finite p)), mul_one,
    ← pointedMean, pointedMean_eq_vertexPotential] at h
  exact h

theorem vertexPotential_finite (p : ℕ) : vertexPotential p ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (normalizedPartition_ne_zero partition_finite p)

theorem vertexPotential_positive (p : ℕ) : 0 < vertexPotential p :=
  pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (normalizedPartition_ne_top p))

theorem vertexPotential_toReal (p : ℕ) : (vertexPotential p).toReal = (criticalF p)⁻¹ := by
  rw [vertexPotential, ENNReal.toReal_inv, normalizedPartition,
    ENNReal.toReal_ofReal (criticalF_pos partition_finite p).le]

end CriticalFK.F14
