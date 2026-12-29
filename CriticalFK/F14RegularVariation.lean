import CriticalFK.F14LogProfile

namespace CriticalFK.F14
open Filter
open scoped Topology

/-- The explicit logarithmic profile is unchanged by a bounded additive shift. -/
theorem logProfile_shift (c : ℝ) :
    Tendsto (fun x : ℝ => logProfile (x + c) / logProfile x) atTop (𝓝 1) := by
  have hx : Tendsto (fun x : ℝ => (x + c) / x) atTop (𝓝 1) := by
    have hh := (tendsto_inv_atTop_zero.const_mul c).const_add 1
    simp only [mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hp
    field_simp
  have hl : Tendsto (fun x : ℝ => Real.log ((x + c) / x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hx
  have hi : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlog : Tendsto (fun x : ℝ => Real.log (x + c) / Real.log x) atTop (𝓝 1) := by
    have hh := (hl.mul hi).const_add 1
    simp only [zero_mul, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (max 1 (-c))] with x hp
    have hxp : 0 < x := by have := lt_of_le_of_lt (le_max_left 1 (-c)) hp; linarith
    have hxc : 0 < x + c := by have := lt_of_le_of_lt (le_max_right 1 (-c)) hp; linarith
    have hln : Real.log x ≠ 0 := ne_of_gt (Real.log_pos (lt_of_le_of_lt (le_max_left _ _) hp))
    rw [Real.log_div (ne_of_gt hxc) (ne_of_gt hxp)]
    field_simp
    ring
  have hh := hlog.div (hx.pow 2) (by norm_num)
  simp only [one_pow, div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (max 1 (-c))] with x hp
  have hxp : 0 < x := by have := lt_of_le_of_lt (le_max_left 1 (-c)) hp; linarith
  have hxc : 0 < x + c := by have := lt_of_le_of_lt (le_max_right 1 (-c)) hp; linarith
  have hln : Real.log x ≠ 0 := ne_of_gt (Real.log_pos (lt_of_le_of_lt (le_max_left _ _) hp))
  change (Real.log (x + c) / Real.log x) / (((x + c) / x) ^ 2) = _
  unfold logProfile
  field_simp [ne_of_gt hxp, ne_of_gt hxc, hln, Real.pi_ne_zero]

/-- Natural truncation in an additive shift disappears eventually. -/
theorem logProfile_nat_shift (a b : ℕ) :
    Tendsto (fun p : ℕ => logProfile ((p + a - b : ℕ) : ℝ) / logProfile p) atTop (𝓝 1) := by
  have hh := (logProfile_shift ((a : ℝ) - b)).comp tendsto_natCast_atTop_atTop
  apply hh.congr'
  filter_upwards [eventually_ge_atTop b] with p hp
  simp only [Function.comp_apply, Nat.cast_sub (by omega : b ≤ p + a), Nat.cast_add]
  congr 2
  ring

theorem criticalF_nat_shift
    (ha : Tendsto (fun p : ℕ => criticalF p / logProfile p) atTop (𝓝 1))
    (a b : ℕ) : Tendsto (fun p : ℕ => criticalF (p + a - b) / criticalF p)
      atTop (𝓝 1) := by
  have ht : Tendsto (fun p : ℕ => p + a - b) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n + b)] with p hp
    omega
  have hh := ((ha.comp ht).div ha (by norm_num)).mul (logProfile_nat_shift a b)
  simp only [div_self (by norm_num : (1 : ℝ) ≠ 0), one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (b + 2)] with p hp
  have hp2 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hq2 : (1 : ℝ) < (p + a - b : ℕ) := by exact_mod_cast (show 1 < p + a - b by omega)
  change ((criticalF (p + a - b) / logProfile ((p + a - b : ℕ) : ℝ)) /
    (criticalF p / logProfile p)) *
    (logProfile ((p + a - b : ℕ) : ℝ) / logProfile p) = _
  field_simp [ne_of_gt (logProfile_pos hp2), ne_of_gt (logProfile_pos hq2)]

end CriticalFK.F14
