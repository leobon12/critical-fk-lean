import CriticalFK.F10SpectralAsymptotic

/-! Stability of the logarithmic coefficient scale under shifts and rounding. -/
noncomputable section
open Filter
open scoped Topology
namespace CriticalFK.F10

theorem shifted_log_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (n + k) / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff := (Real.tendsto_log_comp_add_sub_log k).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (hdiff.div_atTop hlog).add_const 1
  norm_num only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnlog : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  dsimp only [Function.comp_apply]
  field_simp
  ring

theorem log_square_asymptotic_unshift (f : ℕ → ℝ) (c : ℝ) (k : ℕ)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * f (n + k))
      atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * f n) atTop (𝓝 c) := by
  have h₁ := ((tendsto_natCast_div_add_atTop (k : ℝ)).inv₀ (by norm_num)).pow 2
  have h₂ := (shifted_log_ratio k).inv₀ (by norm_num)
  have ht := h.mul (h₁.mul h₂)
  norm_num only [inv_one, one_pow, one_mul, mul_one] at ht
  apply (tendsto_add_atTop_iff_nat k).mp
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnlog : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  have hnk0 : (n : ℝ) + k ≠ 0 := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnklog : Real.log ((n : ℝ) + k) ≠ 0 :=
    (Real.log_pos (lt_of_lt_of_le hn1 (le_add_of_nonneg_right (Nat.cast_nonneg k)))).ne'
  push_cast
  field_simp

theorem floor_mul_log_ratio {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.log (⌊t * n⌋₊ : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hf := (tendsto_nat_floor_mul_div_atTop ht.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := hf.log ht.ne'
  have hln : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (hlog.div_atTop hln).add_const 1
  norm_num only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_nat_floor_mul_atTop t ht).eventually (eventually_ge_atTop 1)] with n hn hf1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf0 : (⌊t * n⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (show ⌊t * n⌋₊ ≠ 0 by omega)
  have hnlog : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [Real.log_div hf0 hn0]
  field_simp
  ring

theorem log_square_asymptotic_floor (f : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * f n) atTop (𝓝 c))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * f ⌊t * n⌋₊)
      atTop (𝓝 (c / t ^ 2)) := by
  have hf := (tendsto_nat_floor_mul_div_atTop ht.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc := h.comp (tendsto_nat_floor_mul_atTop t ht)
  have hs := (hc.mul (floor_mul_log_ratio ht)).div (hf.pow 2) (pow_ne_zero _ ht.ne')
  norm_num only [mul_one] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_nat_floor_mul_atTop t ht).eventually (eventually_ge_atTop 2)] with n hn hf2
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf0 : (⌊t * n⌋₊ : ℝ) ≠ 0 := by exact_mod_cast (show ⌊t * n⌋₊ ≠ 0 by omega)
  have hflog : Real.log (⌊t * n⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊t * n⌋₊ by omega))).ne'
  dsimp only [Function.comp_apply, Pi.div_apply]
  field_simp

end CriticalFK.F10
