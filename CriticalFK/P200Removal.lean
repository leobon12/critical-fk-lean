import CriticalFK.P200Grid

/-! U6.1c, deterministic clause. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P200
open CriticalFK.S10

/-- The powers of two in the final estimate. -/
theorem power_count {q C B E d ε δ : ℝ} {n : ℕ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hδ : δ = (2 : ℝ) ^ (-(n : ℤ)))
    (h : q * (δ / 4) ^ 2 ≤ C * Real.rpow 2 (-(n : ℝ) * d)) :
    q * (B * (E * Real.rpow δ (2 - ε))) ≤ 16 * C * B * E * (Real.rpow 2 (-(d - ε))) ^ n := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδr : δ = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [hδ, ← Real.rpow_intCast]; push_cast; rfl
  have e1 : Real.rpow δ (2 - ε) = δ ^ 2 * (2 : ℝ) ^ ((n : ℝ) * ε) := by
    show δ ^ (2 - ε) = _
    rw [Real.rpow_sub hδ0, Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hδ0.le]
    congr 1
    rw [hδr, ← Real.rpow_mul h2.le]
    congr 1; ring
  have e2 : (Real.rpow 2 (-(d - ε))) ^ n = (2 : ℝ) ^ (-(n : ℝ) * d) * (2 : ℝ) ^ ((n : ℝ) * ε) := by
    show ((2 : ℝ) ^ (-(d - ε))) ^ n = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, ← Real.rpow_add h2]
    congr 1; ring
  rw [e1, e2]
  have hp : 0 ≤ 16 * (B * (E * (2 : ℝ) ^ ((n : ℝ) * ε))) := by positivity
  have := mul_le_mul_of_nonneg_right h hp
  calc _ = q * (δ / 4) ^ 2 * (16 * (B * (E * (2 : ℝ) ^ ((n : ℝ) * ε)))) := by ring
    _ ≤ _ := this
    _ = _ := by
      show C * (2 : ℝ) ^ (-(n : ℝ) * d) * _ = _
      ring

/-- U6.1c, deterministic clause, with no hypothesis. -/
theorem U6_1c_removal_of : CriticalFK.S10.U6_1c_removal := by
  intro U A _ hS h k hh hk hag
  refine ContinuousLinearMap.ext fun φ => ?_
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport.isCompact
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open U.isOpen φ.tsupport_subset
  obtain ⟨C, d, hC, hd, N₀, hvol⟩ := hS _ hK φ.tsupport_subset
  obtain ⟨ε, hε, hεd⟩ := exists_rat_btwn hd
  have hε' : (0 : ℚ) < ε := by exact_mod_cast hε
  obtain ⟨C₁, hC₁, h₁⟩ := hh _ hK.cthickening hrU ε hε'
  obtain ⟨C₂, hC₂, h₂⟩ := hk _ hK.cthickening hrU ε hε'
  obtain ⟨B, hB, hb⟩ := exists_zoomed_bound φ.contDiff φ.hasCompactSupport
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine this.congr fun n => ?_
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hlim : Tendsto (fun n : ℕ => 16 * C * B * (C₁ + C₂) * (Real.rpow 2 (-(d - ε))) ^ n)
      atTop (𝓝 0) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (r := Real.rpow 2 (-(d - ε)))
      (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    simpa using hq.const_mul (16 * C * B * (C₁ + C₂))
  have hev : ∀ᶠ n : ℕ in atTop, |h φ - k φ| ≤
      16 * C * B * (C₁ + C₂) * (Real.rpow 2 (-(d - ε))) ^ n := by
    filter_upwards [eventually_ge_atTop N₀, hpow.eventually_le_const (by positivity : 0 < r / 2),
      hpow.eventually_le_const one_pos] with n hn hnr hn1
    have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    obtain ⟨q, hq1, hq2⟩ := one_scale hag φ (E := (C₁ + C₂) *
      Real.rpow ((2 : ℝ) ^ (-(n : ℤ))) (2 - (ε : ℝ))) hB hδ hn1 hb (by
        rintro ψ hψ z ⟨w, hw, hzw⟩
        have hz : z ∈ Metric.cthickening r (tsupport (φ : ℂ → ℝ)) :=
          Metric.mem_cthickening_of_dist_le z w r _ hw (by linarith)
        have hball : Metric.closedBall z ((2 : ℝ) ^ (-(n : ℤ))) ⊆ points U := by
          intro y hy
          refine hrU (Metric.mem_cthickening_of_dist_le y w r _ hw ?_)
          have := dist_triangle y z w
          have := Metric.mem_closedBall.1 hy
          linarith
        show |h _ - k _| ≤ _
        have a1 := h₁ ψ hψ z hz _ hδ hn1 hball
        have a2 := h₂ ψ hψ z hz _ hδ hn1 hball
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add a1 a2))
    refine hq1.trans (power_count hB.le (by linarith) rfl ?_)
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))).1 (hq2.trans (hvol n hn))
  have h0 : |h φ - k φ| ≤ 0 := ge_of_tendsto hlim hev
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end CriticalFK.P200
