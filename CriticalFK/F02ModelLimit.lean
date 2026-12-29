import CriticalFK.F02Scaling

/-! Pointwise scaling limit of a power-log singularity. -/

noncomputable section

open Complex Filter
open scoped Topology

namespace CriticalFK.F02

theorem cpow_positive_real_mul {r : ℝ} (hr : 0 < r) (w s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  by_cases hw : w = 0
  · subst w
    by_cases hs : s = 0 <;> simp [hs]
  · rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hw),
      log_ofReal_mul hr hw, add_mul, exp_add, cpow_def_of_ne_zero hw,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le]

theorem log_div_positive_real {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    log (w / (r : ℂ)) = log w - (Real.log r : ℂ) := by
  rw [div_eq_inv_mul, ← ofReal_inv, log_ofReal_mul (inv_pos.mpr hr) hw,
    Real.log_inv, ofReal_neg]
  ring

theorem singularModel_scaled_identity (α β : ℝ) {N : ℝ} (hN : 1 < N)
    {w : ℂ} (hw : w ≠ 0) :
    singularModel α β (1 + w / N) / (singularityScale α β N : ℂ) =
      (-w) ^ (α : ℂ) * (1 - log (-w) / (Real.log N : ℂ)) ^ (β : ℂ) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hL : 0 < Real.log N := Real.log_pos hN
  have hLc : (Real.log N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hsub : 1 - (1 + w / (N : ℂ)) = (-w) / N := by ring
  have hp : ((-w) / (N : ℂ)) ^ (α : ℂ) = (N ^ (-α) : ℝ) * (-w) ^ (α : ℂ) := by
    rw [div_eq_inv_mul, ← ofReal_inv, cpow_positive_real_mul (inv_pos.mpr hN0),
      ← ofReal_cpow (inv_nonneg.mpr hN0.le), ← Real.rpow_neg_eq_inv_rpow]
  have hl : -log ((-w) / (N : ℂ)) =
      (Real.log N : ℂ) * (1 - log (-w) / (Real.log N : ℂ)) := by
    rw [log_div_positive_real hN0 (neg_ne_zero.mpr hw)]
    field_simp
    ring
  rw [singularModel, hsub, hp, hl, cpow_positive_real_mul hL,
    ← ofReal_cpow hL.le, singularityScale, ofReal_mul]
  have hpN : ((N ^ (-α) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN0 _).ne'
  have hpL : (((Real.log N) ^ β : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hL _).ne'
  field_simp

theorem singularModel_scaled_limit (α β : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun n : ℕ => singularModel α β (1 + w / n) /
      (singularityScale α β n : ℂ)) atTop (𝓝 ((-w) ^ (α : ℂ))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => (Real.log n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      (tendsto_inv_atTop_zero.comp hlog).ofReal
  have hq : Tendsto (fun n : ℕ => 1 - log (-w) / (Real.log n : ℂ)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hz))
  have hp := (hq.cpow (tendsto_const_nhds : Tendsto (fun _ : ℕ => (β : ℂ)) atTop (𝓝 (β : ℂ)))
    (show (1 : ℂ) ∈ slitPlane by exact Or.inl (by norm_num)))
  have ht : Tendsto (fun n : ℕ => (-w) ^ (α : ℂ) *
      (1 - log (-w) / (Real.log n : ℂ)) ^ (β : ℂ)) atTop (𝓝 ((-w) ^ (α : ℂ))) := by
    simpa only [one_cpow, mul_one] using tendsto_const_nhds.mul hp
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  simpa using
    (singularModel_scaled_identity α β (N := (n : ℝ)) (by exact_mod_cast hn) hw).symm

end CriticalFK.F02
