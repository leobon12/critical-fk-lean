import CriticalFK.F14RunCentered
import CriticalFK.F14LogProfile

namespace CriticalFK.F14
open Filter
open scoped ENNReal Topology

noncomputable def runDeviationMass (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' ns : List ℕ, if t ≤ |(ns.sum : ℝ) - k| then runLaw k ns else 0

theorem runDeviationMass_le_one (k : ℕ) (t : ℝ) : runDeviationMass k t ≤ 1 := by
  calc
    _ ≤ ∑' ns, runLaw k ns := ENNReal.tsum_le_tsum fun ns => by split_ifs <;> simp
    _ = 1 := runLaw_sum k

theorem runDeviationMass_fourth (k : ℕ) {t : ℝ} (ht : 0 < t) :
    runDeviationMass k t ≤ ENNReal.ofReal
      ((12 * (k : ℝ) ^ 2 + 26 * k) / t ^ 4) := by
  have hb : runDeviationMass k t * ENNReal.ofReal (t ^ 4) ≤
      12 * (k : ℝ≥0∞) ^ 2 + 26 * k := by
    rw [runDeviationMass, ← ENNReal.tsum_mul_right, ← runLaw_fourth_central]
    apply ENNReal.tsum_le_tsum
    intro ns
    split_ifs with h
    · apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.ofReal_le_ofReal
      calc
        t ^ 4 ≤ |(ns.sum : ℝ) - k| ^ 4 := pow_le_pow_left₀ ht.le h _
        _ = _ := by rw [Even.pow_abs (by decide : Even 4)]
    · simp
  have ht0 : ENNReal.ofReal (t ^ 4) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have htfin : ENNReal.ofReal (t ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : ENNReal.ofReal (12 * (k : ℝ) ^ 2 + 26 * k) =
      12 * (k : ℝ≥0∞) ^ 2 + 26 * k := by norm_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), he]
  exact (ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htfin)).mpr hb

theorem runDeviationMass_toReal (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (runDeviationMass k t).toReal ≤ (12 * (k : ℝ) ^ 2 + 26 * k) / t ^ 4 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (runDeviationMass_fourth k ht)
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ (12 * (k : ℝ) ^ 2 + 26 * k) / t ^ 4 by positivity)] using h

/-- The fourth moment makes atypically short rings negligible even after
division by the critical disk profile. -/
theorem runDeviationMass_profile {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => (runDeviationMass k (δ * k)).toReal / logProfile k)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun k : ℕ => (Real.log k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb : Tendsto (fun k : ℕ => (Real.pi ^ 2 / (8 * δ ^ 4)) *
      (12 + 26 * (k : ℝ)⁻¹) * (Real.log k)⁻¹) atTop (𝓝 0) := by
    simpa using (((hinv.const_mul 26).const_add 12).const_mul
      (Real.pi ^ 2 / (8 * δ ^ 4))).mul hlog
  apply squeeze_zero' _ _ hb
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact div_nonneg ENNReal.toReal_nonneg (logProfile_pos (by exact_mod_cast (by omega : 1 < k))).le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hl : 0 < logProfile k := logProfile_pos (by exact_mod_cast (by omega : 1 < k))
    calc
      _ ≤ ((12 * (k : ℝ) ^ 2 + 26 * k) / (δ * k) ^ 4) / logProfile k :=
        div_le_div_of_nonneg_right (runDeviationMass_toReal k (mul_pos hδ hk0)) hl.le
      _ = _ := by
        unfold logProfile
        field_simp [ne_of_gt hδ, ne_of_gt hk0, Real.pi_ne_zero]

theorem runDeviationMass_criticalF
    (ha : Tendsto (fun p : ℕ => criticalF p / logProfile p) atTop (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => (runDeviationMass k (δ * k)).toReal / criticalF k)
      atTop (𝓝 0) := by
  have hh := (runDeviationMass_profile hδ).div ha (by norm_num)
  simp only [zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hl : logProfile k ≠ 0 := ne_of_gt (logProfile_pos (by exact_mod_cast (by omega : 1 < k)))
  change ((runDeviationMass k (δ * k)).toReal / logProfile k) /
    (criticalF k / logProfile k) = _
  field_simp

end CriticalFK.F14
