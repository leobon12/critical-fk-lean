import CriticalFK.F14SpineIdentities
import CriticalFK.F14LogProfile

namespace CriticalFK.F14
open Filter
open scoped ENNReal Topology

/-- A mark at one of the `nodes + 1` vertices of the recursive disk. -/
noncomputable def pointedPartition (p : ℕ) : ℝ≥0∞ :=
  ∑' d : DiskCode, perimeterWeight p d * (d.nodes + 1 : ℕ)

theorem partition_le_pointedPartition (p : ℕ) : partition p ≤ pointedPartition p := by
  apply ENNReal.tsum_le_tsum
  intro d
  change perimeterWeight p d ≤ perimeterWeight p d * (d.nodes + 1 : ℕ)
  have h : (1 : ℝ≥0∞) ≤ (d.nodes + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ d.nodes + 1)
  calc perimeterWeight p d = perimeterWeight p d * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h bot_le

theorem pointedMean_eq (p : ℕ) :
    (∑' d : DiskCode, diskMass p d * (d.nodes + 1 : ℕ)) =
      pointedPartition p / partition p := by
  simp only [diskMass, pointedPartition, perimeterWeight, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro d
  ac_rfl

theorem mean_pointed_balance (p : ℕ) :
    diskMeanVolume p + ((p : ℝ≥0∞) + 2) * (∑' d, diskMass p d) =
      2 * (pointedPartition p / partition p) := by
  rw [← pointedMean_eq]
  simp only [diskMeanVolume, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply tsum_congr
  intro d
  by_cases hz : diskMass p d = 0
  · simp [hz]
  · obtain ⟨hd, hdp⟩ := diskMass_ne_zero hz
    have h := disk_nodes_volume d hd
    rw [hdp] at h
    have hc : (d.volume : ℝ≥0∞) + p + 2 = 2 * ((d.nodes + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : d.volume + p + 2 = 2 * (d.nodes + 1))
    calc diskMass p d * d.volume + ((p : ℝ≥0∞) + 2) * diskMass p d =
        diskMass p d * ((d.volume : ℝ≥0∞) + p + 2) := by ring
      _ = _ := by rw [hc]; ring

theorem mean_volume_finite_of_pointed (p : ℕ) (h : pointedPartition p < ⊤) :
    diskMeanVolume p < ⊤ := by
  have hd : pointedPartition p / partition p ≠ ⊤ := by
    rw [ne_eq, ENNReal.div_eq_top]
    simp [ne_of_gt (partition_positive p), ne_of_lt h]
  have hbound : diskMeanVolume p ≤ 2 * (pointedPartition p / partition p) := by
    rw [← mean_pointed_balance]
    exact le_add_right le_rfl
  exact lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by simp) hd))

theorem mean_volume_real_of_pointed (hpoint : ∀ p, pointedPartition p =
    ENNReal.ofReal (criticalC ^ p)) (p : ℕ) :
    (diskMeanVolume p).toReal = 2 / criticalF p - p - 2 := by
  have hf : ∀ p, partition p < ⊤ := fun p =>
    lt_of_le_of_lt (partition_le_pointedPartition p) (by rw [hpoint p]; simp)
  have hmv : diskMeanVolume p ≠ ⊤ :=
    ne_of_lt (mean_volume_finite_of_pointed p (by rw [hpoint p]; simp))
  have hc : 0 ≤ criticalC ^ p := (pow_pos criticalC_pos p).le
  have hbal := mean_pointed_balance p
  rw [diskMass_sum p (ne_of_lt (hf p)), mul_one, hpoint p] at hbal
  have hr := congrArg ENNReal.toReal hbal
  rw [ENNReal.toReal_add hmv (by simp), ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hc] at hr
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hr
  have hratio : criticalC ^ p / (partition p).toReal = 1 / criticalF p := by
    unfold criticalF
    rw [inv_pow]
    field_simp [ne_of_gt criticalC_pos, ne_of_gt (partition_toReal_pos hf p)]
  rw [hratio] at hr
  simp only [div_eq_mul_inv, one_mul] at hr ⊢
  linarith

theorem criticalC_sq : criticalC ^ 2 = 8 := by
  unfold criticalC criticalX
  norm_num [div_pow, mul_pow, Real.sq_sqrt]

theorem logProfile_linear_decay :
    Tendsto (fun p : ℕ => logProfile p * ((p : ℝ) + 2)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hratio : Tendsto (fun x : ℝ => 1 + 2 * x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (2 : ℝ)).const_add 1
  have hh := ((hlog.mul hratio).const_mul (8 / Real.pi ^ 2)).comp
    tendsto_natCast_atTop_atTop
  simp only [zero_mul, mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  dsimp [logProfile]
  field_simp

theorem criticalF_linear_decay
    (ha : Tendsto (fun p : ℕ => criticalF p /
      (8 * Real.log p / (Real.pi ^ 2 * (p : ℝ) ^ 2))) atTop (𝓝 1)) :
    Tendsto (fun p : ℕ => criticalF p * ((p : ℝ) + 2)) atTop (𝓝 0) := by
  have hh := ha.mul logProfile_linear_decay
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
  have hn : logProfile p ≠ 0 := ne_of_gt (logProfile_pos (by exact_mod_cast hp.trans_lt' (by norm_num : 1 < 2)))
  change criticalF p / logProfile p * (logProfile p * ((p : ℝ) + 2)) = _
  rw [← mul_assoc, div_mul_cancel₀ _ hn]

/-- The remaining volume enumeration is isolated in the explicit pointed sum. -/
theorem mean_volume_asymptotic_of_pointed
    (hpoint : ∀ p, pointedPartition p = ENNReal.ofReal (criticalC ^ p))
    (ha : Tendsto (fun p : ℕ => criticalF p /
      (8 * Real.log p / (Real.pi ^ 2 * (p : ℝ) ^ 2))) atTop (𝓝 1)) :
    Tendsto (fun p : ℕ => (diskMeanVolume p).toReal /
      (criticalC ^ 2 / (4 * criticalF p))) atTop (𝓝 1) := by
  have hf : ∀ p, partition p < ⊤ := fun p =>
    lt_of_le_of_lt (partition_le_pointedPartition p) (by rw [hpoint p]; simp)
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((criticalF_linear_decay ha).div_const 2)
  have hh' : Tendsto (fun p : ℕ => 1 - criticalF p * ((p : ℝ) + 2) / 2) atTop (𝓝 1) := by
    simpa using hh
  apply hh'.congr
  intro p
  rw [mean_volume_real_of_pointed hpoint, criticalC_sq]
  field_simp [ne_of_gt (criticalF_pos hf p)]
  ring

end CriticalFK.F14
