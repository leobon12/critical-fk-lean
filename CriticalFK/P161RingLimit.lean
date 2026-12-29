import CriticalFK.P161RingTail

/-! After the tilt: the inner perimeter and all partial counts are close to the outer ones. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P161
open S08

def badRuns (k : ℕ) (ε : ℝ) : Set (List ℕ) :=
  {runs : List ℕ | |(runs.sum : ℝ) / k - 1| > ε ∨ RingDiscrepancy runs ε}

lemma badRuns_mono {k : ℕ} {e ε : ℝ} (h : e ≤ ε) : badRuns k ε ⊆ badRuns k e := by
  rintro r (hr | ⟨i, hi, hr⟩)
  · exact Or.inl (lt_of_le_of_lt h hr)
  · exact Or.inr ⟨i, hi, lt_of_le_of_lt h hr⟩

lemma ringLaw_bad (hr : S03.E3_3) {c r : ℝ} (hc : 0 < c) (h0 : 0 < r) (h1 : r < 1)
    (hf : ∀ n, c * r ^ n ≤ S03.f n) {k : ℕ} (hk : 0 < k) {ε t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 8) :
    ringLaw S03.f k (badRuns k ε) ≤ ENNReal.ofReal
      (4 / c * ((k + 1) * ((2 - r) * Real.exp (3 * t ^ 2 - t * ε)) ^ k)) := by
  have h2 : 0 < 2 - r := by linarith
  have hden : 0 < c * (1 / (2 - r)) ^ k := by positivity
  rw [ringLaw_apply]
  calc _ ≤ (ENNReal.ofReal (c * (1 / (2 - r)) ^ k))⁻¹ *
        ENNReal.ofReal (4 * (k + 1) * Real.exp ((3 * t ^ 2 - t * ε) * k)) :=
        mul_le_mul' (ENNReal.inv_le_inv.mpr (ringTotal_lower hc h0 h1 hf k)) (bad_mass hr hk ht0 ht)
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden.le)]
      congr 1
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) (3 * t ^ 2 - t * ε), one_div, inv_pow]
      field_simp

theorem ring_runs_tendsto (hr : S03.E3_3) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k : ℕ => ringLaw S03.f k (badRuns k ε)) atTop (𝓝 0) := by
  set e := min ε (1 / 2) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  set δ : ℝ := e ^ 2 / 12 with hδ
  have hδ0 : 0 < δ := by positivity
  have hx : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ0
  obtain ⟨u, hu0, hu⟩ := exists_between (show (0 : ℝ) < min 1 (Real.exp δ - 1) from
    lt_min one_pos (by linarith))
  have hu1 : u < 1 := hu.trans_le (min_le_left _ _)
  have hu2 : 1 + u < Real.exp δ := by have := hu.trans_le (min_le_right _ _); linarith
  obtain ⟨c, hc, hf⟩ := f_lower hr (r := 1 - u) (by linarith) (by linarith)
  set ρ : ℝ := (2 - (1 - u)) * Real.exp (3 * (e / 6) ^ 2 - e / 6 * e) with hρ
  have hρ0 : 0 < ρ := mul_pos (by linarith) (Real.exp_pos _)
  have hρ1 : ρ < 1 := by
    have e1 : 3 * (e / 6) ^ 2 - e / 6 * e = -δ := by rw [hδ]; ring
    rw [hρ, e1, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith
  have hlim : Tendsto (fun k : ℕ => 4 / c * (((k : ℝ) + 1) * ρ ^ k)) atTop (𝓝 0) := by
    have hρ' : |ρ| < 1 := by rwa [abs_of_pos hρ0]
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hρ'
    have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hρ'
    have h3 := (h1.add h2).const_mul (4 / c)
    rw [add_zero, mul_zero] at h3
    exact h3.congr fun k => by ring
  have h0 := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (measure_mono (badRuns_mono (min_le_left _ _))).trans
    (ringLaw_bad hr hc (by linarith) (by linarith) hf hk (by positivity) (by linarith))

end CriticalFK.P161
