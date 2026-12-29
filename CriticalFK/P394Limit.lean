import CriticalFK.P442Factors
import CriticalFK.P73Proofs

/-! Polynomial lower bound of the ring normalizer, and the elementary limit
which absorbs the polynomial factors into the exponential tail. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P394
open P161 S08

/-- The normalizer decays at most like the inverse square of the perimeter. -/
lemma total_lower (hr : S03.E3_3) : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k ≥ N,
    ENNReal.ofReal (c / (k + 1 : ℝ) ^ 2) ≤ ringTotal S03.f k := by
  obtain ⟨C, _, hC, _, H⟩ := (P75.U3_criticalDisk_of hr).2.2.1
  obtain ⟨N, hN⟩ := P442.normalizer_limit hr (ε := 1 / 2) (by norm_num)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * Real.log 2 / 2, by positivity, N, fun k hk => ?_⟩
  apply ENNReal.ofReal_le_of_le_toReal
  have hf := f_pos hr k
  have h1 : (1 / 2 : ℝ) < (ringTotal S03.f k).toReal / S03.f k := by
    have h := (abs_lt.mp (hN k hk)).1
    change _ < (ringTotal S03.f k).toReal / S03.f k - 1 at h
    linarith
  rw [lt_div_iff₀ hf] at h1
  have h2 : C * Real.log 2 / (k + 1 : ℝ) ^ 2 ≤ S03.f k := by
    refine le_trans ?_ (H k).1
    gcongr
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc C * Real.log 2 / 2 / (k + 1 : ℝ) ^ 2 = 1 / 2 * (C * Real.log 2 / (k + 1 : ℝ) ^ 2) := by ring
    _ ≤ 1 / 2 * S03.f k := by gcongr
    _ ≤ _ := h1.le

/-- A stretched exponential beats every power of the scale. -/
lemma poly_exp_limit {α β D C c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hc : 0 < c)
    {p P : ℕ → ℝ} {k : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (h : ∀ᶠ n in atTop, (p n) ^ α ≤ P n ∧ P n ≤ k n ∧ (k n : ℝ) ≤ (p n) ^ β) :
    Tendsto (fun n => C * (p n) ^ D * (k n + 1 : ℝ) ^ 4 * Real.exp (-c * P n)) atTop (𝓝 0) := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((D + 4 * β) / α) c hc).comp
    ((tendsto_rpow_atTop hα).comp hp)).const_mul (C * 16)
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hp.eventually_ge_atTop 1] with n hn
    have : 0 ≤ p n := by linarith
    positivity
  · filter_upwards [hp.eventually_ge_atTop 1, h] with n hn hh
    have h0 : 0 < p n := by linarith
    have hb : 1 ≤ (p n) ^ β := Real.one_le_rpow hn hβ.le
    have hk : (k n + 1 : ℝ) ≤ 2 * (p n) ^ β := by linarith [hh.2.2]
    have e1 : ((p n) ^ α) ^ ((D + 4 * β) / α) = (p n) ^ D * ((p n) ^ β) ^ 4 := by
      rw [← Real.rpow_mul h0.le, mul_div_cancel₀ _ hα.ne', Real.rpow_add h0,
        ← Real.rpow_natCast ((p n) ^ β) 4, ← Real.rpow_mul h0.le]
      congr 2
      push_cast; ring
    have he : Real.exp (-c * P n) ≤ Real.exp (-c * (p n) ^ α) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hh.1]
    simp only [Function.comp_apply]
    rw [e1]
    calc _ ≤ C * (p n) ^ D * (2 * (p n) ^ β) ^ 4 * Real.exp (-c * (p n) ^ α) := by gcongr
      _ = _ := by ring

end CriticalFK.P394
