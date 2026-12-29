import CriticalFK.F04WeightedTimeIdentity

/-! # The mean lifetime estimate, uniformly over compact localizations. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

theorem integral_localLaw_time {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) :
    (∫ w, (boxExit z a b T w : ℝ) ∂localLaw P z a b T) = (killedPower 2 z)⁻¹ *
      ∫ w, (boxExit z a b T w : ℝ) * killedPower 2 (z + w.val (boxExit z a b T w)) ∂P := by
  rw [localLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_localWeight hP z a b T).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (w : CadlagPath) : (ENNReal.ofReal (localWeight z a b T w)).toReal = localWeight z a b T w :=
    ENNReal.toReal_ofReal (localWeight_nonneg z a b T w)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  change (ENNReal.ofReal (localWeight z a b T w)).toReal * _ = _
  rw [he]
  unfold localWeight
  ring

theorem localLaw_mean_time_le {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    (∫ w, (boxExit z a b T w : ℝ) ∂localLaw P z a b T) ≤ (z.1 + z.2) / 2 := by
  have hpos : z ∈ positiveQuadrant := ⟨ha.trans_le hz.1.1, ha.trans_le hz.2.1⟩
  rw [integral_localLaw_time hP, boxExit_weighted_time hP ha hz T]
  have h := mul_le_mul_of_nonneg_left (boxExit_occupation_budget hP ha hz T)
    (inv_nonneg.mpr (killedPower_nonneg 2 z))
  have he : (killedPower 2 z)⁻¹ * killedPower 1 z = z.1 + z.2 := by
    have hs := (add_pos hpos.1 hpos.2).ne'
    simp only [killedPower, if_pos hpos, inv_inv, pow_one]
    field_simp
  rw [he] at h
  linarith

theorem localLaw_lintegral_time_le {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    (∫⁻ w, (boxExit z a b T w : ℝ≥0∞) ∂localLaw P z a b T) ≤
      ENNReal.ofReal ((z.1 + z.2) / 2) := by
  letI := localLaw_probability hP ha hz T
  have hm := measurable_boxExit (Markov.raw_increment_filtration hP) z a b T
  have hi : Integrable (fun w => (boxExit z a b T w : ℝ)) (localLaw P z a b T) := by
    apply Semigroup.bounded_integrable (NNReal.continuous_coe.measurable.comp hm) (C := T)
    intro w
    change |(boxExit z a b T w : ℝ)| ≤ (T : ℝ)
    rw [abs_of_nonneg (boxExit z a b T w).coe_nonneg]
    exact_mod_cast boxExit_le z a b T w
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun w => (boxExit z a b T w).coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at he
  rw [← he]
  exact ENNReal.ofReal_le_ofReal (localLaw_mean_time_le hP ha hz T)

#print axioms localLaw_mean_time_le
#print axioms localLaw_lintegral_time_le

end CriticalFK.F04.Localization
