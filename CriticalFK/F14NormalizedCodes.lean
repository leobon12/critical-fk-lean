import CriticalFK.F14Truncated
import CriticalFK.F14Pointing

namespace CriticalFK.F14
open scoped ENNReal

theorem criticalX_ennreal : ENNReal.ofReal criticalX =
    ENNReal.ofReal criticalC⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
  rw [← critical_scale, ENNReal.ofReal_mul (inv_nonneg.mpr criticalC_pos.le)]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem criticalCinv_ennreal_sq : (ENNReal.ofReal criticalC⁻¹) ^ 2 = (8 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr criticalC_pos.le), inv_pow, criticalC_sq]
  norm_num [ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_div_of_pos]

theorem normalized_exposure (p l r e v w : ℕ) (he : p + e = 2 + l + r) :
    ENNReal.ofReal criticalC⁻¹ ^ p * ENNReal.ofReal criticalX ^ (e + v + w) =
      (8 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ e *
        (ENNReal.ofReal criticalC⁻¹ ^ l * ENNReal.ofReal criticalX ^ v) *
        (ENNReal.ofReal criticalC⁻¹ ^ r * ENNReal.ofReal criticalX ^ w) := by
  let c := ENNReal.ofReal criticalC⁻¹
  let x := ENNReal.ofReal criticalX
  change c ^ p * x ^ (e + v + w) = 8⁻¹ * 2⁻¹ ^ e * (c ^ l * x ^ v) * (c ^ r * x ^ w)
  have hx : x = c * (2 : ℝ≥0∞)⁻¹ := criticalX_ennreal
  have hc : c ^ 2 = (8 : ℝ≥0∞)⁻¹ := criticalCinv_ennreal_sq
  calc
    _ = c ^ p * x ^ e * x ^ v * x ^ w := by rw [pow_add, pow_add]; ring
    _ = c ^ (p + e) * (2 : ℝ≥0∞)⁻¹ ^ e * x ^ v * x ^ w := by
      conv_lhs => arg 1; arg 1; arg 2; rw [hx, mul_pow]
      rw [pow_add]
      ring
    _ = _ := by rw [he, pow_add, pow_add, hc]; ring

theorem normalizedCodeWeight_eq (d : DiskCode) :
    normalizedCodeWeight d = ENNReal.ofReal criticalC⁻¹ ^ d.perimeter * diskWeight d := by
  induction d with
  | point => simp [normalizedCodeWeight, DiskCode.perimeter, diskWeight, DiskCode.WellFormed, DiskCode.volume]
  | bridge a b ia ib =>
    rw [normalizedCodeWeight, ia, ib]
    by_cases ha : a.WellFormed <;> by_cases hb : b.WellFormed
    · simp only [diskWeight, if_pos ha, if_pos hb, DiskCode.perimeter, DiskCode.WellFormed,
        ha, hb, and_self, ite_true, DiskCode.volume]
      simpa only [zero_add, pow_zero, mul_one] using
        (normalized_exposure (a.perimeter + b.perimeter + 2) a.perimeter b.perimeter
          0 a.volume b.volume (by omega)).symm
    · simp [diskWeight, DiskCode.WellFormed, ha, hb]
    · simp [diskWeight, DiskCode.WellFormed, ha, hb]
    · simp [diskWeight, DiskCode.WellFormed, ha, hb]
  | ring p s ns a b ia ib =>
    by_cases hc : RingCompatible p ns a b
    · rw [normalizedCodeWeight, if_pos hc, ia, ib]
      have hshape : 0 < p ∧ 0 < ns.length ∧ a.perimeter = ns.sum ∧
          b.perimeter + 2 = p + ns.length := hc
      by_cases ha : a.WellFormed <;> by_cases hb : b.WellFormed
      · have hw : (DiskCode.ring p s ns a b).WellFormed :=
          ⟨hshape.1, hshape.2.1, hshape.2.2.1, hshape.2.2.2, ha, hb⟩
        simp only [diskWeight, if_pos ha, if_pos hb, if_pos hw, DiskCode.perimeter,
          DiskCode.volume, runWeight]
        exact (normalized_exposure p a.perimeter b.perimeter (ns.length + ns.sum)
          a.volume b.volume (by omega)).symm
      · simp [diskWeight, DiskCode.WellFormed, ha, hb]
      · simp [diskWeight, DiskCode.WellFormed, ha, hb]
      · simp [diskWeight, DiskCode.WellFormed, ha, hb]
    · have hw : ¬ (DiskCode.ring p s ns a b).WellFormed := by
        intro h
        exact hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      simp [normalizedCodeWeight, hc, diskWeight, hw]

theorem normalized_partition_bound (p : ℕ) :
    ENNReal.ofReal criticalC⁻¹ ^ p * partition p ≤ 2 := by
  rw [partition, ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' d, normalizedCodeWeight d := by
      apply ENNReal.tsum_le_tsum
      intro d
      split_ifs with h
      · rw [normalizedCodeWeight_eq, h]
      · simp
    _ ≤ 2 := normalizedCodeWeight_sum_le

theorem partition_finite (p : ℕ) : partition p < ⊤ := by
  have hfin : ENNReal.ofReal criticalC⁻¹ ^ p * partition p ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (normalized_partition_bound p)
  have hpos : ENNReal.ofReal criticalC⁻¹ ^ p ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr criticalC_pos)))
  by_contra hn
  have ht : partition p = ⊤ := top_unique (le_of_not_gt hn)
  simp [ht, hpos] at hfin

end CriticalFK.F14
