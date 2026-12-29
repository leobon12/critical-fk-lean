import CriticalFK.F04BoxDriftBounds
import CriticalFK.F04LocalChangeOfLaw

/-! # The raw occupation budget which gives the transformed lifetime estimate. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup CriticalFK.F04.Markov

lemma killed_perimeter_drift_le {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    pairGenerator (killedPower 1) z ≤ -2 * killedPower 2 z := by
  rw [killed_perimeter_generator hz, killedPower, if_pos hz]
  have hxy : 0 < 2 * z.1 * z.2 := mul_pos (mul_pos (by norm_num) hz.1) hz.2
  have hS : 0 < (z.1 + z.2) ^ 2 := sq_pos_of_pos (add_pos hz.1 hz.2)
  have h : 2 * ((z.1 + z.2) ^ 2)⁻¹ ≤ 1 / (2 * z.1 * z.2) := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hS hxy).mpr
    nlinarith [sq_nonneg (z.1 - z.2)]
  linarith

lemma perimeter_driftIntegral_le {a b : ℝ} (ha : 0 < a)
    {w : CadlagPath} {z : ℝ × ℝ} {τ : ℝ≥0}
    (hp : ∀ t < τ, z + w.val t ∈ Icc a b ×ˢ Icc a b) :
    driftIntegral (pairGenerator (killedPower 1)) z τ w ≤
      -2 * driftIntegral (killedPower 2) z τ w := by
  obtain ⟨B, _, hB⟩ := killed_generator_local_bound 1 (b := b) ha
  have hG := intervalIntegrable_before_box (measurable_pairGenerator (measurable_killedPower 1)) hB hp
  have hH := intervalIntegrable_before_box (measurable_killedPower 2)
    (fun q hq => killedPower_on_box_bound 2 ha hq) hp
  change (∫ r in (0 : ℝ)..(τ : ℝ), pairGenerator (killedPower 1) (z + w.val r.toNNReal)) ≤
    -2 * ∫ r in (0 : ℝ)..(τ : ℝ), killedPower 2 (z + w.val r.toNNReal)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo τ.coe_nonneg hG (hH.const_mul (-2))
  intro r hr
  have ht : r.toNNReal < τ := by
    have hc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
    exact_mod_cast (show (r.toNNReal : ℝ) < (τ : ℝ) by rw [hc]; exact hr.2)
  have hb := hp r.toNNReal ht
  exact killed_perimeter_drift_le ⟨ha.trans_le hb.1.1, ha.trans_le hb.2.1⟩

theorem boxExit_occupation_budget {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    2 * (∫ w, driftIntegral (killedPower 2) z (boxExit z a b T w) w ∂P) ≤ killedPower 1 z := by
  letI := hP.1
  obtain ⟨B, hB0, hB⟩ := killed_generator_local_bound 1 (b := b) ha
  have hG := integrable_boxExit_drift hP (measurable_pairGenerator (measurable_killedPower 1))
    hB0 hB z T
  have hH := integrable_boxExit_drift hP (measurable_killedPower 2) (b := b)
    (show 0 ≤ (a ^ 2)⁻¹ by positivity) (fun q hq => killedPower_on_box_bound 2 ha hq) z T
  have h1 := boxExit_power_mean hP 1 ha hz T
  change (∫ w, killedPower 1 (z + w.val (boxExit z a b T w)) -
    driftIntegral (pairGenerator (killedPower 1)) z (boxExit z a b T w) w ∂P) = _ at h1
  rw [integral_sub (integrable_stopped_power hP ha hz T 1) hG] at h1
  have hnonneg : 0 ≤ ∫ w, killedPower 1 (z + w.val (boxExit z a b T w)) ∂P :=
    integral_nonneg fun w => killedPower_nonneg 1 _
  have hle := integral_mono_ae hG (hH.const_mul (-2))
    (ae_of_all _ fun w => perimeter_driftIntegral_le ha (fun t ht => boxExit_before z a b T w ht))
  rw [integral_const_mul] at hle
  linarith

#print axioms killed_perimeter_drift_le
#print axioms boxExit_occupation_budget

end CriticalFK.F04.Localization
