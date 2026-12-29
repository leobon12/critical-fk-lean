import CriticalFK.P394Tail
import CriticalFK.P394Limit
import CriticalFK.S20StatementsDiscrete

/-! U10.3.ring: unit slope of all short chunks, uniformly under polynomial domination. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical Topology
namespace CriticalFK.P394
open P161 S08

/-- Explicit bound for the normalized tilted ring, all chunks at once. -/
lemma ringLaw_badChunks (hr : S03.E3_3) {c D ε P t : ℝ} (hc : 0 < c) (hP : 0 ≤ P)
    (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8) (htD : 3 * t * D ≤ ε / 2) {k : ℕ}
    (hk : ENNReal.ofReal (c / (k + 1 : ℝ) ^ 2) ≤ ringTotal S03.f k) :
    ringLaw S03.f k (badChunks D ε P) ≤
      ENNReal.ofReal (4 / c * (k + 1 : ℝ) ^ 4 * Real.exp (-(t * ε / 2) * P)) := by
  have hden : 0 < c / (k + 1 : ℝ) ^ 2 := by positivity
  rw [ringLaw_apply]
  refine (mul_le_mul' (ENNReal.inv_le_inv.mpr hk)
    (tilted_numerator hr hP ht ht8 htD k)).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos hden, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden.le)]
  congr 1
  field_simp

/-- U10.3.ring, p.184, without hypotheses. -/
theorem U10_3_ring_of : CriticalFK.S20.U10_3_ring := by
  intro α β D ε hα hβ hD hε p P k Q hp h hQ
  have hr : S03.E3_3 := P73.E3_3_of
  obtain ⟨c, hc, N, hN⟩ := total_lower hr
  set t : ℝ := min (1 / 8) (ε / (6 * D)) with htdef
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht8 : t ≤ 1 / 8 := min_le_left _ _
  have htD : 3 * t * D ≤ ε / 2 := by
    have h1 : t ≤ ε / (6 * D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hlim := ENNReal.tendsto_ofReal (poly_exp_limit (D := D) (C := 4 / c) (c := t * ε / 2)
    hα hβ (by positivity) (by positivity) hp h)
  rw [ENNReal.ofReal_zero] at hlim
  have hkt : ∀ᶠ n in atTop, N ≤ k n := by
    filter_upwards [((tendsto_rpow_atTop hα).comp hp).eventually_ge_atTop (N : ℝ), h] with n h1 h2
    have : (N : ℝ) ≤ k n := h1.trans (h2.1.trans h2.2.1)
    exact_mod_cast this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hkt, h, hp.eventually_ge_atTop 0] with n hn hh hp0
  have hP : 0 ≤ P n := (Real.rpow_nonneg hp0 α).trans hh.1
  change Q n (badChunks D ε (P n)) ≤ _
  refine (hQ n _).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right (ringLaw_badChunks hr hc hP ht.le ht8 htD (hN _ hn)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp0 D)]
  congr 1
  ring

end CriticalFK.P394

#print axioms CriticalFK.P394.U10_3_ring_of
