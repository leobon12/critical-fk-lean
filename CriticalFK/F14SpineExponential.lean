import CriticalFK.F14PowerLogComparison

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma pointed_quarter_exponential_moment :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ p : ℕ in atTop,
      (∑' q : ℕ, pointedSpineKernel p q *
        ENNReal.ofReal (exp ((1 / 4 : ℝ) * |log ((q : ℝ) / p)|))) ≤ C := by
  obtain ⟨Cplus, hCplus, hp⟩ := pointed_positive_quarter_moment
  obtain ⟨Cminus, hCminus, hm⟩ := pointed_inverse_quarter_moment
  refine ⟨2 * (Cplus + Cminus), by finiteness, ?_⟩
  filter_upwards [hp, hm, eventually_ge_atTop 1] with p hp hm hp1
  calc
    _ ≤ ∑' q, pointedSpineKernel p q * (2 *
        (natPowerWeight (1 / 4 : ℝ) q / natPowerWeight (1 / 4 : ℝ) p +
          natPowerWeight (-(1 / 4 : ℝ)) q / natPowerWeight (-(1 / 4 : ℝ)) p)) :=
      ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_left
        (regularized_power_pair_ennreal p q (by omega) (by norm_num) (by norm_num)) zero_le
    _ = 2 * ((∑' q, pointedSpineKernel p q *
        (natPowerWeight (1 / 4 : ℝ) q / natPowerWeight (1 / 4 : ℝ) p)) +
      (∑' q, pointedSpineKernel p q *
        (natPowerWeight (-(1 / 4 : ℝ)) q / natPowerWeight (-(1 / 4 : ℝ)) p))) := by
      simp_rw [mul_left_comm (pointedSpineKernel p _), ENNReal.tsum_mul_left,
        mul_add, ENNReal.tsum_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (pointed_power_ratio_bound hp) (pointed_power_ratio_bound hm)) zero_le

lemma vertexPotential_le_volume_eventually :
    ∀ᶠ p : ℕ in atTop, vertexPotential p ≤ diskMeanVolume p := by
  have hl := mean_volume_scaled_tendsto.eventually (eventually_gt_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hl] with p hp
  apply (ENNReal.toReal_le_toReal (vertexPotential_finite p) (ne_of_lt (mean_volume_finite p))).mp
  rw [vertexPotential_toReal, inv_eq_one_div, div_le_iff₀ (criticalF_pos partition_finite p)]
  exact hp.le

lemma spineKernel_le_twice_pointed :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, spineKernel p q ≤ 2 * pointedSpineKernel p q := by
  filter_upwards [vertexPotential_le_volume_eventually, eventually_ge_atTop 1] with p hp hp1
  have hv := mean_volume_positive p (by omega)
  have hf := (mean_volume_finite p).ne
  have hc : 2 * vertexPotential p / diskMeanVolume p ≤ 2 := by
    calc
      _ ≤ 2 * diskMeanVolume p / diskMeanVolume p :=
        ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hp zero_le) _
      _ = _ := by
        rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hv.ne' hf, mul_one]
  intro q
  exact (spineKernel_pointed_bound p q (by omega)).trans
    (mul_le_mul_of_nonneg_right hc zero_le)

theorem spine_log_exponential_moment :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ p : ℕ in atTop,
      (∑' q : ℕ, spineKernel p q *
        ENNReal.ofReal (exp (θ * |log ((q : ℝ) / p)|))) ≤ C := by
  obtain ⟨C, hC, hb⟩ := pointed_quarter_exponential_moment
  refine ⟨1 / 4, by norm_num, 2 * C, by finiteness, ?_⟩
  filter_upwards [hb, spineKernel_le_twice_pointed] with p hp hc
  calc
    _ ≤ ∑' q, (2 * pointedSpineKernel p q) *
        ENNReal.ofReal (exp ((1 / 4 : ℝ) * |log ((q : ℝ) / p)|)) :=
      ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_right (hc q) zero_le
    _ = 2 * ∑' q, pointedSpineKernel p q *
        ENNReal.ofReal (exp ((1 / 4 : ℝ) * |log ((q : ℝ) / p)|)) := by
      simp only [mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp zero_le

end CriticalFK.F14
