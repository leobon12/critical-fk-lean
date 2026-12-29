import CriticalFK.P31HalfSums
import CriticalFK.P31Centering
import CriticalFK.P31Transport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma half_tail_first {κ r δ : ℝ} (hκ : 0 ≤ κ) (hr : 1 < r) (hδ : 0 < δ) :
    (∫⁻ x in Ioi δ, ENNReal.ofReal x ∂halfMeasure κ r).toReal =
      κ * δ ^ (1 - r) / (r - 1) := by
  have h := half_tail_power (q := 1) hκ hδ hr
  simp only [Real.rpow_one] at h
  rw [h, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg hκ (Real.rpow_nonneg hδ.le _)) (by linarith)

lemma half_shell_telescope {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 1 < r) (n : ℕ) :
    bandMean (halfMeasure κ r) (shell n) =
      κ * cutoff (n + 1) ^ (1 - r) / (r - 1) -
        κ * cutoff n ^ (1 - r) / (r - 1) := by
  have he : (∫⁻ x in Ioi (cutoff (n + 1)), ENNReal.ofReal x ∂halfMeasure κ r) =
      (∫⁻ x in shell n, ENNReal.ofReal x ∂halfMeasure κ r) +
        ∫⁻ x in Ioi (cutoff n), ENNReal.ofReal x ∂halfMeasure κ r := by
    rw [← Ioc_union_Ioi_eq_Ioi (cutoff_antitone (Nat.le_succ n)),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi (le_refl (cutoff n)))]
    rfl
  have hfin : ∀ m, (∫⁻ x in Ioi (cutoff m), ENNReal.ofReal x ∂halfMeasure κ r) ≠ ⊤ := by
    intro m
    have h := half_tail_power (q := 1) hκ (cutoff_pos m) hr
    simp only [Real.rpow_one] at h
    rw [h]
    exact ENNReal.ofReal_ne_top
  have hre := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (shell_first_finite hκ (by linarith) n) (hfin n),
    half_tail_first hκ hr (cutoff_pos _), half_tail_first hκ hr (cutoff_pos _)] at hre
  unfold bandMean
  linarith

lemma half_centering_sum {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 1 < r) (n : ℕ) :
    (∑ k ∈ Finset.range n, bandMean (halfMeasure κ r) (shell k)) =
      κ * cutoff n ^ (1 - r) / (r - 1) - κ / (r - 1) := by
  induction n with
  | zero => simp [cutoff]
  | succ n ih => rw [Finset.sum_range_succ, ih, half_shell_telescope hκ hr]; ring

lemma compensation_balance {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool) (n : ℕ) :
    (∑ k ∈ Finset.range n, bandMean (halfMeasure c r) (shell k)) -
      (∑ k ∈ Finset.range n, bandMean (halfMeasure (c * positiveWeight skew r) r) (shell k)) +
      cutoffDrift c r skew 1 = cutoffDrift c r skew (cutoff n) := by
  rcases eq_or_lt_of_le r.property.1 with hr | hr
  · simp [← hr, positiveWeight_one, cutoffDrift]
  · rw [half_centering_sum hc hr,
      half_centering_sum (mul_nonneg hc (positiveWeight_pos skew r).le) hr,
      cutoffDrift_eq, cutoffDrift_eq, Real.one_rpow, mul_one]
    ring

end CriticalFK.P31
