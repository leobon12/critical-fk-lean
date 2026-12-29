import IGBlueprint.Lib.N79_1CmnRng

/-! P206: the harmonic ring uniqueness argument with boundary Fourier limits.
The estimates are the annular Fourier argument of `N79_1CmnRng`; their input
here is the limit of each mode, independently of the choice of sleeve profile. -/
noncomputable section
open MeasureTheory Set Filter Topology Complex IGBlueprint Metric
open scoped Real
namespace CriticalFK.P206
open IGBlueprint.Lib.N79_1Cmn

variable {r : ℝ} {w : ℂ → ℝ}

theorem mode_pos_eq_of_limit (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w) {n : ℕ} (hn : n ≠ 0)
    (ht : Tendsto (mode w n) (𝓝[<] 1) (𝓝 0)) :
    ∃ α : ℂ, ∀ ρ : ℝ, r < ρ → ρ < 1 → mode w n ρ = -α * (((ρ ^ n)⁻¹ - ρ ^ n : ℝ) : ℂ) := by
  obtain ⟨α, β, h⟩ := mode_pos hr hw hn
  have hc : ContinuousAt (fun ρ : ℝ => α * (ρ : ℂ) ^ n + β * ((ρ : ℂ) ^ n)⁻¹) 1 := by
    have h1 : ContinuousAt (fun ρ : ℝ => (ρ : ℂ) ^ n) 1 := (Complex.continuous_ofReal.pow n).continuousAt
    exact (continuousAt_const.mul h1).add (continuousAt_const.mul (h1.inv₀ (by simp)))
  have hl : Tendsto (mode w n) (𝓝[<] 1) (𝓝 (α * ((1 : ℝ) : ℂ) ^ n + β * (((1 : ℝ) : ℂ) ^ n)⁻¹)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ((near_one hr1).mono fun ρ hρ => (h ρ hρ.1 hρ.2).symm)
  have h0 := tendsto_nhds_unique hl ht
  simp only [Complex.ofReal_one, one_pow, mul_one, inv_one] at h0
  refine ⟨α, fun ρ h1 h2 => ?_⟩
  rw [h ρ h1 h2, eq_neg_of_add_eq_zero_right h0]
  push_cast
  ring

theorem mode_zero_eq_of_limit (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w)
    (ht : Tendsto (mode w 0) (𝓝[<] 1) (𝓝 0)) :
    ∃ b : ℝ, ∀ ρ : ℝ, r < ρ → ρ < 1 → mode w 0 ρ = ((b * Real.log ρ : ℝ) : ℂ) := by
  obtain ⟨a, b, h⟩ := mode_zero hr hw
  have hc : ContinuousAt (fun ρ : ℝ => ((a + b * Real.log ρ : ℝ) : ℂ)) 1 :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_log one_ne_zero)))
  have hl : Tendsto (mode w 0) (𝓝[<] 1) (𝓝 ((a + b * Real.log 1 : ℝ) : ℂ)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ((near_one hr1).mono fun ρ hρ => (h ρ hρ.1 hρ.2).symm)
  have h0 := tendsto_nhds_unique hl ht
  rw [Real.log_one, mul_zero, add_zero, Complex.ofReal_eq_zero] at h0
  exact ⟨b, fun ρ h1 h2 => by rw [h ρ h1 h2, h0, zero_add]⟩

theorem mode_decay_of_limits (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w)
    (ht : ∀ n : ℕ, Tendsto (mode w n) (𝓝[<] 1) (𝓝 0)) :
    ∃ t D q : ℝ, r < t ∧ t < 1 ∧ 0 ≤ D ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (n : ℕ) (ρ : ℝ), t ≤ ρ → ρ < 1 →
      ‖mode w n ρ‖ ≤ D * (1 - ρ) * ((n + 1) * q ^ n) := by
  let s := (r + 1) / 2
  let t := (s + 1) / 2
  have hs1 : r < s := by simp only [s]; linarith
  have hs2 : s < 1 := by simp only [s]; linarith
  have ht1 : s < t := by simp only [t]; linarith
  have ht2 : t < 1 := by simp only [t]; linarith
  clear_value t
  clear_value s
  have hs0 : 0 < s := hr.trans hs1
  have ht0 : 0 < t := hs0.trans ht1
  obtain ⟨M, hM0, hM⟩ := mode_bound hr hw hs1 hs2
  obtain ⟨b, hb⟩ := mode_zero_eq_of_limit hr hr1 hw (ht 0)
  have h1s : 0 < 1 - s := by linarith
  refine ⟨t, 2 * M / (1 - s) + |b| / t, s / t, hs1.trans ht1, ht2, by positivity, by positivity, (div_lt_one ht0).2 ht1,
    fun n ρ h1 h2 => ?_⟩
  have hρ0 : 0 < ρ := ht0.trans_le h1
  have h3 : 0 < 1 - ρ := by linarith
  have hrρ : r < ρ := (hs1.trans ht1).trans_le h1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hb ρ hrρ h2, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h4 : |Real.log ρ| ≤ (1 - ρ) / t := by
      rw [abs_of_nonpos (Real.log_nonpos hρ0.le h2.le)]
      have h5 := Real.one_sub_inv_le_log_of_pos hρ0
      have h6 : ρ⁻¹ - 1 = (1 - ρ) / ρ := by field_simp
      have h7 : (1 - ρ) / ρ ≤ (1 - ρ) / t := div_le_div_of_nonneg_left h3.le ht0 h1
      linarith
    have h8 : 0 ≤ 2 * M / (1 - s) * (1 - ρ) := by positivity
    have h9 := mul_le_mul_of_nonneg_left h4 (abs_nonneg b)
    have h10 : |b| * ((1 - ρ) / t) = |b| / t * (1 - ρ) := by ring
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    linarith
  · obtain ⟨α, hα⟩ := mode_pos_eq_of_limit hr hr1 hw hn.ne' (ht n)
    have key : ∀ x : ℝ, 0 < x → (x ^ n)⁻¹ - x ^ n = (x ^ n)⁻¹ * (1 - x ^ (2 * n)) := by
      intro x hx
      have : x ^ n ≠ 0 := by positivity
      rw [two_mul, pow_add]; field_simp
    have hA : ‖α‖ * (1 - s) ≤ M * s ^ n := by
      have h4 := hM n
      rw [hα s hs1 hs2, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, key s hs0] at h4
      have h5 : s ^ (2 * n) ≤ s := by
        calc s ^ (2 * n) ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs2.le (by omega)
          _ = s := pow_one s
      have h6 : (s ^ n)⁻¹ * (1 - s) ≤ |(s ^ n)⁻¹ * (1 - s ^ (2 * n))| :=
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (le_abs_self _)
      have h7 := (mul_le_mul_of_nonneg_left h6 (norm_nonneg α)).trans h4
      have h8 : 0 < s ^ n := by positivity
      calc ‖α‖ * (1 - s) = ‖α‖ * ((s ^ n)⁻¹ * (1 - s)) * s ^ n := by field_simp
        _ ≤ M * s ^ n := mul_le_mul_of_nonneg_right h7 h8.le
    have hB : |(ρ ^ n)⁻¹ - ρ ^ n| ≤ (t ^ n)⁻¹ * (2 * n * (1 - ρ)) := by
      rw [key ρ hρ0]
      have h5 : ρ ^ (2 * n) ≤ 1 := pow_le_one₀ hρ0.le h2.le
      have h6 := one_add_mul_le_pow (a := ρ - 1) (by linarith) (2 * n)
      rw [add_sub_cancel] at h6
      push_cast at h6
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ ht0.le h1 n)) (by linarith) (by linarith)
        (by positivity)
    have hA' : ‖α‖ ≤ M * s ^ n / (1 - s) := (le_div_iff₀ h1s).2 hA
    rw [hα ρ hrρ h2, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖α‖ * |(ρ ^ n)⁻¹ - ρ ^ n| ≤ M * s ^ n / (1 - s) * ((t ^ n)⁻¹ * (2 * n * (1 - ρ))) :=
          mul_le_mul hA' hB (abs_nonneg _) (by positivity)
      _ = 2 * M / (1 - s) * (1 - ρ) * (n * (s / t) ^ n) := by rw [div_pow]; field_simp
      _ ≤ (2 * M / (1 - s) + |b| / t) * (1 - ρ) * ((n + 1) * (s / t) ^ n) := by
          have : 0 ≤ |b| / t := by positivity
          gcongr <;> linarith

/-- Zero limits of all Fourier modes force uniform vanishing at the circle.
No boundedness assumption on the harmonic function is made. -/
theorem ring_zero_of_mode_limits (hr : 0 < r) (hr1 : r < 1)
    (hw : Harmonic (Rg r) w)
    (ht : ∀ n : ℕ, Tendsto (mode w n) (𝓝[<] 1) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ < 1, ∀ z : ℂ, ρ < ‖z‖ → ‖z‖ < 1 → |w z| < ε := by
  obtain ⟨t, D, q, h1, h2, hD, hq0, hq1, hdec⟩ := mode_decay_of_limits hr hr1 hw ht
  have hS := summable_modes hq0 hq1
  let S : ℝ := ∑' m : ℤ, ((m.natAbs : ℝ) + 1) * q ^ m.natAbs
  have hS0 : 0 ≤ S := tsum_nonneg fun m => by positivity
  have hK : 0 < D * S + 1 := by positivity
  refine ⟨max t (1 - ε / (D * S + 1)), max_lt h2 (by linarith [div_pos hε hK]), fun z hz hz1 => ?_⟩
  have h3 : t < ‖z‖ := (le_max_left _ _).trans_lt hz
  have h4 : 1 - ‖z‖ < ε / (D * S + 1) := by linarith [(le_max_right t (1 - ε / (D * S + 1))).trans_lt hz]
  have h5 : circleMap 0 ‖z‖ (arg z) = z := by rw [circleMap_zero, Complex.norm_mul_exp_arg_mul_I]
  have h6 := sum_modes hr hw (h1.trans h3) hz1 (B := fun n => D * (1 - ‖z‖) * (((n : ℝ) + 1) * q ^ n))
    (fun n => hdec n ‖z‖ h3.le hz1) (hS.mul_left _) (arg z)
  rw [h5, tsum_mul_left] at h6
  have h7 : 0 < 1 - ‖z‖ := by linarith
  calc |w z| ≤ D * (1 - ‖z‖) * S := h6
    _ ≤ (1 - ‖z‖) * (D * S + 1) := by linarith
    _ < ε := (lt_div_iff₀ hK).1 h4


end CriticalFK.P206
