import CriticalFK.P188Density
import CriticalFK.S03StatementsVolume
import Mathlib.Analysis.Real.Pi.Bounds

/-! The uniform parity local limit in the units of the sphere size `n`, from (3.8). -/
noncomputable section
open Set Filter Topology Real
namespace CriticalFK.P188
open CriticalFK.S03 (d B v h volumeMass)

lemma tendsto_log_nat : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- In a fixed perimeter window `log p` is `log n / 2` up to a relative error which tends to zero. -/
lemma log_ratio {ulo uhi : ℝ} (h0 : 0 < ulo) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, ulo ≤ p / B n → p / B n ≤ uhi →
      |2 * log p / log n - 1| ≤ δ := by
  set K := |log ulo| + |log uhi| + |log (2 / π)| with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : ∀ᶠ n : ℕ in atTop, 4 * K / δ + 1 < log (n : ℝ) :=
    tendsto_log_nat.eventually_gt_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, ‖log (log (n : ℝ))‖ ≤ δ / 4 * ‖log (n : ℝ)‖ :=
    (isLittleO_log_id_atTop.comp_tendsto tendsto_log_nat).bound (by positivity)
  filter_upwards [h1, h2] with n h1 h2 p hp1 hp2
  have hL : 1 < log (n : ℝ) := lt_of_le_of_lt (by linarith [show 0 ≤ 4 * K / δ by positivity]) h1
  have hL0 : 0 < log (n : ℝ) := by linarith
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hL0
    · exact_mod_cast hn
  have hB : 0 < B n := by unfold S03.B; positivity
  have hu : 0 < p / B n := h0.trans_le hp1
  have hlogp : log p = log (p / B n) + log (2 / π) + log n / 2 + log (log n) := by
    have e : (p : ℝ) = p / B n * (2 / π * sqrt n * log n) := by
      change (p : ℝ) = p / B n * B n; field_simp
    conv_lhs => rw [e]
    rw [log_mul hu.ne' (by positivity), log_mul (by positivity) hL0.ne',
      log_mul (by positivity) (by positivity), log_sqrt hn.le]
    ring
  have hub : |log (p / B n)| ≤ |log ulo| + |log uhi| := by
    have a := log_le_log h0 hp1
    have b := log_le_log hu hp2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (log ulo), le_abs_self (log uhi), abs_nonneg (log ulo),
      abs_nonneg (log uhi)]
  have hKL : K ≤ δ / 4 * log n := by
    have : 4 * K / δ < log n := by linarith
    rw [div_lt_iff₀ hδ] at this; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL0] at h2
  have e : 2 * log p / log n - 1 =
      2 * (log (p / B n) + log (2 / π) + log (log n)) / log n := by
    rw [hlogp]; field_simp; ring
  rw [e, abs_div, abs_of_pos hL0, div_le_iff₀ hL0, abs_mul, abs_two]
  have := abs_add_three (log (p / B n)) (log (2 / π)) (log (log n))
  linarith

lemma window_large {ulo : ℝ} (h0 : 0 < ulo) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < B n ∧ 0 < log (n : ℝ) ∧ ∀ p : ℕ, ulo ≤ p / B n → P ≤ p := by
  have hB : Tendsto B atTop atTop := by
    have a : Tendsto (fun n : ℕ => 2 / π * sqrt n) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    exact a.atTop_mul_atTop₀ tendsto_log_nat
  filter_upwards [hB.eventually_gt_atTop 0, tendsto_log_nat.eventually_gt_atTop 0,
    hB.eventually_ge_atTop (P / ulo)] with n h1 h2 h3
  refine ⟨h1, h2, fun p hp => ?_⟩
  rw [le_div_iff₀ h1] at hp
  rw [div_le_iff₀ h0] at h3
  have : (P : ℝ) ≤ p := by linarith
  exact_mod_cast this

/-- The unit change: `2 n v_p = π² λ² / (8 u²)` with `u = p / B n`, `λ = 2 log p / log n`. -/
lemma unit_change {n p : ℕ} (hB : 0 < B n) (hL : 0 < log (n : ℝ)) (hp : 2 ≤ p) :
    2 * n * v p = π ^ 2 * (2 * log p / log n) ^ 2 / (8 * (p / B n) ^ 2) := by
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hL
    · exact_mod_cast hn
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hs : sqrt (n : ℝ) ^ 2 = n := sq_sqrt hn.le
  have hs0 : sqrt (n : ℝ) ≠ 0 := by positivity
  have e : B n ^ 2 = 4 / π ^ 2 * n * log n ^ 2 := by
    unfold S03.B; rw [mul_pow, mul_pow, hs]; ring
  rw [div_pow (p : ℝ), e, S03.v]
  field_simp
  ring

/-- A relative error `δ` in the scale moves the squared perimeter by at most `10 uhi² δ`. -/
lemma scale_error {ulo uhi u lam δ : ℝ} (h0 : 0 < ulo) (hu1 : ulo ≤ u) (hu2 : u ≤ uhi)
    (hδ : δ ≤ 1 / 2) (hl : |lam - 1| ≤ δ) :
    ulo ^ 2 / 4 ≤ u ^ 2 / lam ^ 2 ∧ ulo ^ 2 / 4 ≤ u ^ 2 ∧
      |u ^ 2 / lam ^ 2 - u ^ 2| ≤ 10 * uhi ^ 2 * δ := by
  have hu0 : 0 < u := h0.trans_le hu1
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hl
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hlp : 0 < lam := by linarith
  have h2 : ulo ^ 2 ≤ u ^ 2 := by gcongr
  have h3 : u ^ 2 ≤ uhi ^ 2 := by gcongr
  have h4 : lam ^ 2 ≤ 4 := by
    calc lam ^ 2 ≤ 2 ^ 2 := by gcongr; linarith
      _ = 4 := by norm_num
  have h5 : 1 / 4 ≤ lam ^ 2 := by
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ lam ^ 2 := by gcongr; linarith
  refine ⟨?_, by linarith [sq_nonneg ulo], ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc ulo ^ 2 / 4 * lam ^ 2 ≤ ulo ^ 2 / 4 * 4 := by gcongr
      _ = ulo ^ 2 := by ring
      _ ≤ u ^ 2 := h2
  · have e : u ^ 2 / lam ^ 2 - u ^ 2 = u ^ 2 * ((1 + lam) * (1 - lam) / lam ^ 2) := by
      field_simp; ring
    have e2 : |(1 + lam) * (1 - lam) / lam ^ 2| ≤ 10 * δ := by
      rw [abs_div, abs_of_pos (pow_pos hlp 2), div_le_iff₀ (by positivity), abs_mul,
        abs_of_pos (by linarith : 0 < 1 + lam), abs_sub_comm 1 lam]
      calc (1 + lam) * |lam - 1| ≤ 5 / 2 * δ := by gcongr; linarith
        _ = 10 * δ * (1 / 4) := by ring
        _ ≤ 10 * δ * lam ^ 2 := by gcongr
    rw [e, abs_mul, abs_of_pos (pow_pos hu0 2)]
    calc u ^ 2 * _ ≤ uhi ^ 2 * (10 * δ) := by gcongr
      _ = _ := by ring

lemma unit_bound {ulo u lam : ℝ} (h0 : 0 < ulo) (hu : ulo ≤ u) (h1 : 0 < lam)
    (h2 : lam ≤ 3 / 2) : π ^ 2 * lam ^ 2 / (8 * u ^ 2) ≤ 3 / ulo ^ 2 := by
  have hpi : π ^ 2 ≤ 10 := by
    calc π ^ 2 ≤ 3.15 ^ 2 := by gcongr; exact Real.pi_lt_d2.le
      _ ≤ 10 := by norm_num
  calc π ^ 2 * lam ^ 2 / (8 * u ^ 2) ≤ 10 * (3 / 2) ^ 2 / (8 * ulo ^ 2) := by gcongr
    _ = 45 / 16 / ulo ^ 2 := by field_simp; norm_num
    _ ≤ 3 / ulo ^ 2 := by gcongr; norm_num

/-- Uniform parity local limit in sphere units. Only (3.8) is used. -/
theorem ReservoirLocalLimit_of (h1 : CriticalFK.S03.E3_8) :
    CriticalFK.S09.ReservoirLocalLimit := by
  intro ulo uhi h0 h01
  refine ⟨fun ε hε => ?_, fun u w hu _ => ⟨d_nonneg _ _, d_le h0 hu⟩, d_continuousOn h0 uhi⟩
  have huhi : 0 < uhi := h0.trans h01
  set m := ulo ^ 2 / 4 with hm
  have hm0 : 0 < m := by positivity
  set δ := min (1 / 2) (ε / (4 * (8 / m ^ 2 * (10 * uhi ^ 2)))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : 8 / m ^ 2 * (10 * uhi ^ 2 * δ) ≤ ε / 4 := by
    have : δ ≤ ε / (4 * (8 / m ^ 2 * (10 * uhi ^ 2))) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨P, hP2, hP⟩ := h1 (ε * ulo ^ 2 / 10) (by positivity)
  filter_upwards [log_ratio (uhi := uhi) h0 hδ0, window_large h0 P] with n hlog hlarge
  obtain ⟨hB, hL, hlarge⟩ := hlarge
  intro p out hp1 hp2 hpar
  have hpP := hlarge p hp1
  have hp : 2 ≤ p := hP2.trans hpP
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hL
    · exact_mod_cast hn
  have hv : 0 < v p := by
    have : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp)
    have : 0 < (p : ℝ) := by positivity
    unfold S03.v; positivity
  have hLLT := hP p hpP (2 * (n : ℤ) - out) (by omega)
  have hlam := hlog p hp1 hp2
  have hbu := unit_change hB hL hp
  set u : ℝ := p / B n with hu
  set lam : ℝ := 2 * log p / log n with hlamdef
  set b : ℝ := 2 * n * v p with hb
  set y : ℝ := 1 - (out : ℝ) / (2 * n) with hy
  have hu0 : 0 < u := h0.trans_le hp1
  have hb0 : 0 < b := by positivity
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlam
  have hl0 : 1 / 2 ≤ lam := by linarith
  have hl3 : lam ≤ 3 / 2 := by linarith
  have hlp : 0 < lam := by linarith
  have hvj : v p * ((2 * (n : ℤ) - out : ℤ) : ℝ) = b * y := by
    rw [hb, hy]; push_cast; field_simp
  set s := π / sqrt 8 / sqrt b with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = u ^ 2 / lam ^ 2 := by
    rw [hs, div_pow, div_pow, sq_sqrt hb0.le, sq_sqrt (by norm_num), hbu]
    field_simp
  have hscale : b * h (v p * ((2 * (n : ℤ) - out : ℤ) : ℝ)) = d s y := by
    rw [hvj]; exact d_scale hb0 _ _
  have hb3 : b ≤ 3 / ulo ^ 2 := hbu.trans_le (unit_bound h0 hp1 hlp hl3)
  have hlip : |d s y - d u y| ≤ ε / 4 := by
    obtain ⟨a1, a2, a3⟩ := scale_error h0 hp1 hp2 hδ1 hlam
    rw [← hs2] at a1 a3
    refine (d_lipschitz hm0 a1 a2 y).trans (le_trans ?_ hδ2)
    gcongr
  have hmain : (n : ℝ) * volumeMass p (2 * (n : ℤ) - out) - d u y =
      b * (volumeMass p (2 * (n : ℤ) - out) / (2 * v p) -
        h (v p * ((2 * (n : ℤ) - out : ℤ) : ℝ))) + (d s y - d u y) := by
    rw [mul_sub, hscale, hb]; field_simp; ring
  rw [hmain]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos hb0]
  have : b * |volumeMass p (2 * (n : ℤ) - out) / (2 * v p) -
      h (v p * ((2 * (n : ℤ) - out : ℤ) : ℝ))| ≤ 3 / ulo ^ 2 * (ε * ulo ^ 2 / 10) := by gcongr
  have e : 3 / ulo ^ 2 * (ε * ulo ^ 2 / 10) = 3 * ε / 10 := by field_simp
  linarith

end CriticalFK.P188
