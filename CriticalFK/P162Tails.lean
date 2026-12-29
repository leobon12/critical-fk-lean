import CriticalFK.S08StatementsCauchy
import CriticalFK.S03StatementsVolume
import CriticalFK.S03StatementsAnalytic
import CriticalFK.P70Units

/-! Analytic ingredients, with their Section 3 dependencies explicit. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma cStar_inv_sq : S03.cStar⁻¹ ^ 2 = (1 / 8 : ℝ) := by
  rw [inv_pow, P70.units_constants.2.2.2.1]
  norm_num

lemma f_shift_ratio (hs : S03.U3_smooth) (k : ℕ → ℕ)
    (hk : ∀ n, |(k n : ℝ) - n| ≤ 2) :
    Tendsto (fun n => S03.f (k n) / S03.f n) atTop (𝓝 1) := by
  obtain ⟨C, hC, hb⟩ := hs.2.2.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (g := fun n : ℕ => C * 2 / n)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact (hb n (k n) (by omega) ((hk n).trans (by linarith))).trans
      (by gcongr; exact hk n)
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma gasket_ratio (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    Tendsto (fun n => S03.gTilde n / S03.f n) atTop (𝓝 2) := by
  obtain ⟨C, N, hC, hN, hb⟩ := hs.1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (g := fun n : ℕ => C / sqrt n)
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hf := (hd.1 n).2.2
    have he : S03.gTilde n / S03.f n - 2 =
        (S03.gTilde n - 2 * S03.f n) / S03.f n := by
      field_simp [hf.ne']
    rw [he, abs_div, abs_of_pos hf]
    apply (div_le_iff₀ hf).2
    exact (hb n hn).2.trans_eq (by ring)
  · exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma disk_tail (hd : S03.U3_criticalDisk) :
    Tendsto (fun n : ℕ => S03.f n / 8 /
      (log n / (π ^ 2 * (n : ℝ) ^ 2))) atTop (𝓝 1) := by
  convert hd.2.1 using 1
  funext n
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma positive_side_tail (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    Tendsto (fun n : ℕ => sideWeight S03.cStar S03.f S03.gTilde n /
      (log n / (π ^ 2 * (n : ℝ) ^ 2))) atTop (𝓝 1) := by
  have hf := f_shift_ratio hs (fun n => n + 2) (by intro n; push_cast; simp)
  have hg := (gasket_ratio hd hs).comp
    (tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id)
  have hh := ((hg.div_const 2).mul hf).mul (disk_tail hd)
  norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one] at hh
  apply hh.congr'
  filter_upwards [] with n
  have hn : ¬ (n : ℤ) ≤ -2 := by omega
  simp only [sideWeight, ite_eq_right hn, cStar_inv_sq, Function.comp_def]
  rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by push_cast; rfl,
    Int.toNat_natCast]
  field_simp [(hd.1 n).2.2.ne', (hd.1 (n + 2)).2.2.ne']

lemma negative_side_tail (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    Tendsto (fun n : ℕ => sideWeight S03.cStar S03.f S03.gTilde (-(n : ℤ)) /
      (log n / (π ^ 2 * (n : ℝ) ^ 2))) atTop (𝓝 1) := by
  have hf := f_shift_ratio hs (fun n => n - 2) (by
    intro n
    by_cases hn : 2 ≤ n
    · rw [Nat.cast_sub hn]
      norm_num
    · have hn' : n ≤ 2 := by omega
      simp only [Nat.sub_eq_zero_of_le hn', Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact_mod_cast hn')
  have hh := hf.mul (disk_tail hd)
  norm_num only [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : -(n : ℤ) ≤ -2 := by omega
  simp only [sideWeight, ite_eq_left hn', cStar_inv_sq]
  rw [show -(-(n : ℤ)) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
    Int.toNat_natCast]
  field_simp [(hd.1 n).2.2.ne']

/-- The two tail clauses use the critical-disk asymptotic and smoothness,
not the volume LLT contained in `S03.L3_6`. -/
theorem side_tails (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    ∀ sign : Bool, Tendsto (fun j : ℕ =>
      sideWeight S03.cStar S03.f S03.gTilde (if sign then (j : ℤ) else -(j : ℤ)) /
        (Real.log j / (Real.pi ^ 2 * (j : ℝ) ^ 2))) atTop (𝓝 1) := by
  intro sign
  cases sign
  · exact negative_side_tail hd hs
  · exact positive_side_tail hd hs

end CriticalFK.P162
