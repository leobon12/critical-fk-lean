import CriticalFK.P76NormalizedDisks
import CriticalFK.P75SpectralBounds

noncomputable section
open Real
open scoped ENNReal BigOperators

namespace CriticalFK.P76
open S03

lemma critical_f_summable (h : S03.U3_criticalDisk) : Summable f := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hC⟩ := h.2.2.1
  obtain ⟨D₁, D₂, hD₁, hD₂, hD⟩ := P75.criticalMoment_uniform_bounds
  apply Summable.of_nonneg_of_le (fun p => (h.1 p).2.2.le) _
    (P75.criticalMoment_hasSum.summable.mul_left (C₂/D₁))
  intro p
  have hp : 0 < (p+1:ℝ)^2 := by positivity
  have hC' := (hC p).2
  have hD' := mul_le_mul_of_nonneg_left (hD p).1 (div_nonneg hC₂.le hD₁.le)
  have he : (C₂/D₁)*(D₁*log (p+2)/(p+1:ℝ)^2) =
      C₂*log (p+2)/(p+1:ℝ)^2 := by field_simp
  rw [he] at hD'
  exact hC'.trans hD'

lemma normalizedPartition_critical (h : S03.U3_criticalDisk) (p : ℕ) :
    normalizedPartition X p = ENNReal.ofReal (f p) := by
  have hc : 0 < cStar := P70.units_constants.2.1
  have hX : 0 < X := P70.units_constants.1
  have he : 2*X = cStar⁻¹ := by
    have hu := P70.units_constants.2.2.2.2
    rw [← one_div]
    apply (eq_div_iff hc.ne').mpr
    nlinarith
  rw [normalizedPartition, f, F, zpow_neg, zpow_natCast,
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc.le p)),
    ENNReal.ofReal_toReal (h.1 p).2.1, he,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hc.le), inv_pow]

lemma normalizedPartition_critical_finite (h : S03.U3_criticalDisk) :
    (∑' p, normalizedPartition X p) ≠ ⊤ := by
  simp_rw [normalizedPartition_critical h]
  exact (critical_f_summable h).tsum_ofReal_ne_top

lemma critical_mass_eq_two {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (he : a = 1+(1/4)*(a*a)) : a = 2 := by
  have hm : (1/4 : ℝ≥0∞)*(a*a) ≠ ⊤ := by finiteness
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (by norm_num) hm] at hr
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofNat] at hr
  have he' : a.toReal = 2 := by nlinarith [sq_nonneg (a.toReal-2)]
  apply le_antisymm
  · exact (ENNReal.toReal_le_toReal ha (by norm_num)).mp (by simpa using he'.le)
  · exact (ENNReal.toReal_le_toReal (by norm_num) ha).mp (by simpa using he'.ge)

theorem normalizedPartition_critical_mass (h : S03.U3_criticalDisk) (hr : S03.E3_3) :
    (∑' p, normalizedPartition X p) = 2 := by
  apply critical_mass_eq_two (normalizedPartition_critical_finite h)
  have he := parameter_fixed_mass (normalizedPartition_fixed hr P70.units_constants.1.le)
  rwa [activity_parameter_critical] at he

theorem normalizedPartition_mass_le_two (h : S03.U3_criticalDisk) (hr : S03.E3_3)
    {x : ℝ} (hxX : x ≤ X) : (∑' p, normalizedPartition x p) ≤ 2 := by
  rw [← normalizedPartition_critical_mass h hr]
  exact ENNReal.tsum_le_tsum (fun p => normalizedPartition_mono p hxX)

/-- Identification with the least recursion uses the stated map recursion.
This helper does not assert any analytic moment representation. -/
theorem normalizedPartition_eq_parameterCoeff (h : S03.U3_criticalDisk) (hr : S03.E3_3)
    {x : ℝ} (hx : 0 ≤ x) (hxX : x < X) :
    normalizedPartition x = parameterCoeff (8*ENNReal.ofReal (2*x)^2) := by
  exact parameterCoeff_unique (activity_parameter_lt_one hx hxX)
    (normalizedPartition_fixed hr hx) (normalizedPartition_mass_le_two h hr hxX.le)

end CriticalFK.P76
