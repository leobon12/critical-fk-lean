import CriticalFK.P417Forced
import CriticalFK.F10TruncatedMGF

/-! P402: exponential moments of one step at the cutoff `(2/π²) r log r`. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P402

def cut (r : ℝ) : ℝ := (2 / Real.pi ^ 2) * r * Real.log r

theorem coeff_bounds : (1 / 8 : ℝ) ≤ 2 / Real.pi ^ 2 ∧ 2 / Real.pi ^ 2 ≤ 1 := by
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  · rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]

theorem cut_bounds {r : ℝ} (hr : Real.exp 8 ≤ r) :
    1 ≤ cut r ∧ r * Real.log r / 8 ≤ cut r ∧ 8 ≤ Real.log r ∧ Real.log (cut r + 2) ≤ 2 * Real.log r := by
  have h9 : 9 ≤ r := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hr0 : 0 < r := by linarith
  have hl : 8 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 hr
  obtain ⟨h1, h2⟩ := coeff_bounds
  have hlow : r * Real.log r / 8 ≤ cut r := by
    unfold cut
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ r * Real.log r by positivity)
    linarith
  refine ⟨by nlinarith, hlow, hl, ?_⟩
  have hx : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have h3 : cut r + 2 ≤ r ^ 2 := by
    have : cut r ≤ 1 * r * (r - 1) := by unfold cut; gcongr
    nlinarith
  calc _ ≤ Real.log (r ^ 2) := Real.log_le_log (by nlinarith) h3
    _ = _ := by rw [Real.log_pow]; norm_num

/-- The tail beyond the cutoff is at most `C / r`. -/
theorem cut_tail : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, Real.exp 8 ≤ r →
    (∑' z : ℤ, if cut r < |(z : ℝ)| then F10.rawWeight z else 0) ≤ ENNReal.ofReal (C / r) := by
  obtain ⟨K, hK, hb⟩ := P417.moment_le (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨24 * K, by positivity, fun r hr => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := cut_bounds hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le hr
  have hc : 0 < cut r := by linarith
  have h := hb _ _ hc le_rfl h1
  refine le_trans (ENNReal.tsum_le_tsum fun z => ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · split_ifs
    · refine le_mul_of_one_le_right zero_le ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have : 0 ≤ |(z : ℝ)| / cut r := by positivity
      exact Real.one_le_rpow (by linarith) (by norm_num)
    · exact le_rfl
  · rw [← Real.rpow_add hc]
    norm_num only
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ hc hr0]
    have h5 : Real.log (cut r + 2) + 4 ≤ 3 * Real.log r := by linarith
    calc K * (Real.log (cut r + 2) + 4) * r ≤ K * (3 * Real.log r) * r := by gcongr
      _ = 24 * K * (r * Real.log r / 8) := by ring
      _ ≤ _ := by gcongr

/-- The truncated increment, at an exponent at most the inverse cutoff. -/
theorem cut_mgf : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, Real.exp 8 ≤ r → ∀ θ : ℝ, |θ| ≤ 1 / cut r →
    (∑' z : ℤ, F10.rawWeight z * ENNReal.ofReal (Real.exp
      (if |(z : ℝ)| ≤ cut r then θ * z else 0))) ≤ ENNReal.ofReal (Real.exp (C / r)) := by
  obtain ⟨A, hA, hmgf⟩ := F10.truncated_mgf_logarithmic
  obtain ⟨T, hT, htail⟩ := cut_tail
  refine ⟨32 * A + T, by positivity, fun r hr θ hθ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := cut_bounds hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le hr
  have hc : 0 < cut r := by linarith
  set N := ⌊cut r⌋₊
  have hN : 1 ≤ N := Nat.floor_pos.2 h1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNc : (N : ℝ) ≤ cut r := Nat.floor_le hc.le
  have hN2 : cut r / 2 ≤ N := by
    have := Nat.lt_floor_add_one (cut r)
    change cut r < (N : ℝ) + 1 at this
    linarith
  have hiff : ∀ z : ℤ, |(z : ℝ)| ≤ cut r ↔ z.natAbs ≤ N := fun z => by
    rw [Nat.le_floor_iff hc.le, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hθN : |θ| ≤ 1 / N := hθ.trans (one_div_le_one_div_of_le (by linarith) hNc)
  have hpt : ∀ z : ℤ, F10.rawWeight z * ENNReal.ofReal (Real.exp
      (if |(z : ℝ)| ≤ cut r then θ * z else 0)) =
      F10.truncatedWeight N z * ENNReal.ofReal (Real.exp (θ * z)) +
        (if cut r < |(z : ℝ)| then F10.rawWeight z else 0) := fun z => by
    unfold F10.truncatedWeight
    by_cases h : |(z : ℝ)| ≤ cut r
    · simp [h, (hiff z).1 h, not_lt.2 h]
    · simp [h, mt (hiff z).2 h, not_le.1 h]
  simp_rw [hpt]
  rw [ENNReal.tsum_add]
  refine (add_le_add (hmgf N hN θ hθN) (htail r hr)).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hx : A * Real.log (N + 2) / N ≤ 32 * A / r := by
    rw [div_le_div_iff₀ (by linarith) hr0]
    have : Real.log (N + 2) ≤ 2 * Real.log r :=
      (Real.log_le_log (by positivity) (by linarith)).trans h4
    calc _ ≤ A * (2 * Real.log r) * r := by gcongr
      _ = 32 * A * (r * Real.log r / 8 / 2) := by ring
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ Real.exp (32 * A / r) + T / r := by gcongr
    _ ≤ Real.exp (32 * A / r) * (1 + T / r) := by
        have : 1 ≤ Real.exp (32 * A / r) := Real.one_le_exp (by positivity)
        have : 0 ≤ T / r := by positivity
        nlinarith
    _ ≤ Real.exp (32 * A / r) * Real.exp (T / r) := by
        gcongr; linarith [Real.add_one_le_exp (T / r)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

def sideWeight (a : Fin 2 × ℤ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * F10.rawWeight a.2

theorem side_sum (f : Fin 2 × ℤ → ℝ≥0∞) {B : ℝ≥0∞}
    (h : ∀ s, ∑' z : ℤ, F10.rawWeight z * f (s, z) ≤ B) :
    ∑' a, sideWeight a * f a ≤ B := by
  rw [ENNReal.tsum_prod']
  simp only [sideWeight, mul_assoc, ENNReal.tsum_mul_left]
  rw [tsum_fintype, Fin.sum_univ_two]
  calc _ ≤ (1 / 2 : ℝ≥0∞) * (B + B) := mul_le_mul_right (add_le_add (h 0) (h 1)) _
    _ = B := by rw [mul_add, ← add_mul, ENNReal.add_halves, one_mul]

theorem sideWeight_sum : ∑' a, sideWeight a ≤ 1 := by
  simpa using side_sum (fun _ => 1) (B := 1) (fun s => by simp [F10.rawWeight_sum])

/-- Both one-step estimates for the raw move with its side. -/
theorem step_moments : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, Real.exp 8 ≤ r →
    (∀ (c : Fin 2) (θ : ℝ), |θ| ≤ 1 / cut r → ∑' a, sideWeight a * ENNReal.ofReal (Real.exp
      (if a.1 = c ∧ |(a.2 : ℝ)| ≤ cut r then θ * a.2 else 0)) ≤
        ENNReal.ofReal (Real.exp (C / r))) ∧
    ∑' a, sideWeight a * ENNReal.ofReal (Real.exp
      (if cut r < |(a.2 : ℝ)| then 1 / 2 else 0)) ≤ ENNReal.ofReal (Real.exp (C / r)) := by
  obtain ⟨A, hA, hmgf⟩ := cut_mgf
  obtain ⟨T, hT, htail⟩ := cut_tail
  refine ⟨A + 3 * T, by positivity, fun r hr => ⟨fun c θ hθ => ?_, ?_⟩⟩
  · have hr0 : 0 < r := (Real.exp_pos 8).trans_le hr
    refine side_sum _ fun s => ?_
    by_cases hs : s = c
    · simp only [hs, true_and]
      refine (hmgf r hr θ hθ).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      gcongr; linarith
    · simp only [hs, false_and, ite_false, Real.exp_zero, ENNReal.ofReal_one, mul_one,
        F10.rawWeight_sum]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  · have hr0 : 0 < r := (Real.exp_pos 8).trans_le hr
    refine side_sum _ fun s => ?_
    have he : Real.exp (1 / 2) ≤ 3 :=
      (Real.exp_le_exp.2 (by norm_num)).trans Real.exp_one_lt_three.le
    calc _ ≤ ∑' z : ℤ, (F10.rawWeight z + ENNReal.ofReal 3 *
          (if cut r < |(z : ℝ)| then F10.rawWeight z else 0)) := by
          refine ENNReal.tsum_le_tsum fun z => ?_
          dsimp only
          split_ifs
          · rw [mul_comm]
            exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _).trans le_add_self
          · simp
      _ ≤ 1 + ENNReal.ofReal 3 * ENNReal.ofReal (T / r) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, F10.rawWeight_sum]
          gcongr; exact htail r hr
      _ = ENNReal.ofReal (3 * T / r + 1) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) zero_le_one,
            ENNReal.ofReal_one, add_comm, mul_div_assoc]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
          gcongr; linarith

end CriticalFK.P402
