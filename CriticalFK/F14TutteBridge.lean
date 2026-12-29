import CriticalFK.F14CodeAggregation
import CriticalFK.P75SpectralIdentification

namespace CriticalFK.F14
open Filter
open scoped ENNReal Topology

theorem tsum_move_third {A B C : Type*} (f : A → B → C → ℝ≥0∞) :
    (∑' a, ∑' b, ∑' c, f a b c) = ∑' c, ∑' a, ∑' b, f a b c := by
  have he (a : A) : (∑' b, ∑' c, f a b c) = ∑' c, ∑' b, f a b c :=
    ENNReal.tsum_comm
  simp_rw [he]
  rw [ENNReal.tsum_comm]

theorem codeAggregate_layer (w : DiskCode → ℝ≥0∞) (p : ℕ) (hp : 0 < p) :
    codeAggregate (diskLayer w) p = F10.diskStep (codeAggregate w) p := by
  unfold codeAggregate
  rw [tsum_diskConstructor]
  have hpoint : (if DiskCode.point.perimeter = p then diskLayer w .point else 0) = 0 := by
    simp [DiskCode.perimeter, hp.ne, hp.ne']
  rw [hpoint, zero_add, codeAggregate_bridge w p hp]
  change _ + _ = F10.diskStep (codeAggregate w) p
  rw [F10.diskStep, if_neg hp.ne']
  congr 1
  · norm_num only [one_div]
  rw [tsum_move_third (fun a b s => ∑' ns, ∑' q,
    if (DiskCode.ring q s ns a b).perimeter = p then
      diskLayer w (.ring q s ns a b) else 0)]
  have he (s : Side) :
      (∑' a, ∑' b, ∑' ns, ∑' q,
        if (DiskCode.ring q s ns a b).perimeter = p then
          diskLayer w (.ring q s ns a b) else 0) =
        (8 : ℝ≥0∞)⁻¹ * ∑' k, ∑' j, (F10.nbKernel k j : ℝ≥0∞) *
          codeAggregate w j * codeAggregate w (p + k - 1) := by
    rw [tsum_move_third (fun a b ns => ∑' q,
      if (DiskCode.ring q s ns a b).perimeter = p then
        diskLayer w (.ring q s ns a b) else 0)]
    simp_rw [codeAggregate_ring w p hp]
    have hh (ns : List ℕ) :
        (if 0 < ns.length then (8 : ℝ≥0∞)⁻¹ * runWeight ns *
          codeAggregate w ns.sum * codeAggregate w (p + ns.length - 2) else 0) =
        (8 : ℝ≥0∞)⁻¹ * (if 0 < ns.length then runWeight ns *
          (codeAggregate w ns.sum * codeAggregate w (p + (ns.length - 1) - 1)) else 0) := by
      by_cases hl : 0 < ns.length
      · have hi : p + ns.length - 2 = p + (ns.length - 1) - 1 := by omega
        simp [hl, hi, mul_assoc]
      · simp [hl]
    simp_rw [hh, ENNReal.tsum_mul_left]
    rw [runWeight_joint_test (fun k j => codeAggregate w j * codeAggregate w (p + k - 1))]
    simp only [mul_assoc]
  simp_rw [he]
  rw [tsum_side]
  simp_rw [F10.coe_nbKernel]
  have hc : (8 : ℝ≥0∞)⁻¹ + 8⁻¹ = 1 / 4 := by
    have h8 : (8 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 8 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [h8, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [← add_mul, hc]

theorem normalizedPartition_fixed : F10.diskStep normalizedPartition = normalizedPartition := by
  funext p
  by_cases hp : p = 0
  · subst p
    simp [F10.diskStep, normalizedPartition_zero]
  · have h := codeAggregate_layer normalizedCodeWeight p (Nat.pos_of_ne_zero hp)
    have he : codeAggregate normalizedCodeWeight = normalizedPartition := by
      funext q
      exact (normalizedPartition_as_codes q).symm
    rw [show diskLayer normalizedCodeWeight = normalizedCodeWeight from
      funext normalizedCodeWeight_fixed] at h
    rw [he] at h
    exact h.symm

/-- The explicit recursive disk codes have the same coefficients as the
minimal Tutte solution; this does not require a planar-map encoding theorem. -/
theorem normalizedPartition_eq_diskCoeff : normalizedPartition = F10.diskCoeff :=
  F10.diskCoeff_unique_normalized normalizedPartition_fixed.le normalizedPartition_sum

theorem criticalF_eq_spectral (p : ℕ) : criticalF p = F10.criticalMoment p := by
  have h := congrFun normalizedPartition_eq_diskCoeff p
  rw [← P75.criticalMoment_eq_diskCoeff p] at h
  have hr := congrArg ENNReal.toReal h
  simpa only [normalizedPartition, ENNReal.toReal_ofReal
    (criticalF_pos partition_finite p).le,
    ENNReal.toReal_ofReal (P75.criticalMoment_pos p).le] using hr

/-- The partition asymptotic now follows from the proved spectral Tutte law. -/
theorem criticalF_asymptotic :
    Tendsto (fun p : ℕ => criticalF p /
      (8 * Real.log p / (Real.pi ^ 2 * (p : ℝ) ^ 2))) atTop (𝓝 1) := by
  have h := P75.criticalMoment_normalized_asymptotic
  convert h using 1
  funext p
  rw [criticalF_eq_spectral]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_pow]
  ring

theorem stopped_word_domination :
    ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, 8 ≤ p₀ ∧ ∀ p ≥ p₀, ∀ w : Word,
      segmentWordMass p w ≤ ENNReal.ofReal (C * rawWeight markedRawWeight w) :=
  stopped_word_domination_of_partition partition_finite criticalF_asymptotic

end CriticalFK.F14
