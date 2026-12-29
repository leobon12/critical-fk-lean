import CriticalFK.F02PowerCoefficients

/-! Euler's Gamma limit gives the normalization of pure-power transfer.
Nonnegative integer singularity exponents are treated separately, since
Gamma is totalized to zero at its poles. -/

noncomputable section

open Filter
open scoped Topology

namespace CriticalFK.F02

theorem real_power_coefficient_gammaSeq (s : ℝ) {n : ℕ} (hn : 0 < n) :
    realPowerCoefficient s n * (n : ℝ) ^ (1 - s) * (1 + s / n) =
      (Real.GammaSeq s n)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (1 - s) = (n : ℝ) / (n : ℝ) ^ s := by
    apply (eq_div_iff (Real.rpow_pos_of_pos hn' s).ne').mpr
    rw [← Real.rpow_add hn', sub_add_cancel, Real.rpow_one]
  rw [hp, realPowerCoefficient, Real.GammaSeq, Finset.prod_range_succ, inv_div]
  have hfact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp
  ring

theorem real_power_coefficient_eventually_zero (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, realPowerCoefficient (-(m : ℝ)) n = 0 := by
  filter_upwards [eventually_gt_atTop m] with n hn
  have hp : ∏ j ∈ Finset.range n, (-(m : ℝ) + j) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
    simp
  simp [realPowerCoefficient, hp]

theorem real_power_coefficient_limit (s : ℝ) :
    Tendsto (fun n : ℕ => realPowerCoefficient s n * (n : ℝ) ^ (1 - s))
      atTop (𝓝 (Real.Gamma s)⁻¹) := by
  by_cases hs : ∀ m : ℕ, s ≠ -(m : ℝ)
  · have hg := (Real.GammaSeq_tendsto_Gamma s).inv₀ (Real.Gamma_ne_zero hs)
    have hfac : Tendsto (fun n : ℕ => 1 + s / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)).div_atTop
          tendsto_natCast_atTop_atTop)
    have he : ∀ᶠ n : ℕ in atTop, 1 + s / (n : ℝ) ≠ 0 :=
      hfac.eventually_ne one_ne_zero
    have ht := hg.div hfac one_ne_zero
    simp only [div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0, he] with n hn he
    exact (eq_div_iff he).mpr (real_power_coefficient_gammaSeq s hn) |>.symm
  · push_neg at hs
    obtain ⟨m, rfl⟩ := hs
    rw [Real.Gamma_neg_nat_eq_zero, inv_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [real_power_coefficient_eventually_zero m] with n hn
    simp [hn]

end CriticalFK.F02
