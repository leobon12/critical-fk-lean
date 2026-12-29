import CriticalFK.P31Intensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

/-- One sign of the jump intensity, with its coefficient separated from the index. -/
def halfMeasure (κ r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun x => ENNReal.ofReal (κ * x ^ (-1 - r)))

instance sigmaFinite_halfMeasure (κ r : ℝ) : SigmaFinite (halfMeasure κ r) :=
  SigmaFinite.withDensity_ofReal _

lemma setLIntegral_halfMeasure (κ r : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in A, f x ∂halfMeasure κ r =
      ∫⁻ x in A, ENNReal.ofReal (κ * x ^ (-1 - r)) * f x := by
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (κ * x ^ (-1 - r)) := by fun_prop
  rw [halfMeasure, restrict_withDensity hA, Measure.restrict_restrict hA,
    inter_eq_left.2 hA0, lintegral_withDensity_eq_lintegral_mul _ hg hf]
  rfl

lemma half_tail_power {κ r q δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hq : q < r) :
    ∫⁻ x in Ioi δ, ENNReal.ofReal (x ^ q) ∂halfMeasure κ r =
      ENNReal.ofReal (κ * δ ^ (q - r) / (r - q)) := by
  have ha : q - 1 - r < -1 := by linarith
  have hi : IntegrableOn (fun x : ℝ => κ * x ^ (q - 1 - r)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt ha hδ).const_mul _
  rw [setLIntegral_halfMeasure κ r measurableSet_Ioi (Ioi_subset_Ioi hδ.le) (by fun_prop)]
  have he : (∫⁻ x in Ioi δ,
      ENNReal.ofReal (κ * x ^ (-1 - r)) * ENNReal.ofReal (x ^ q)) =
      ∫⁻ x in Ioi δ, ENNReal.ofReal (κ * x ^ (q - 1 - r)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hδ.trans hx
    rw [← ENNReal.ofReal_mul (mul_nonneg hκ (Real.rpow_nonneg hx0.le _))]
    congr 1
    rw [mul_assoc, ← Real.rpow_add hx0]
    congr 2
    ring
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hδ,
      show q - 1 - r + 1 = q - r by ring]
    have h1 : q - r ≠ 0 := by linarith
    have h2 : r - q ≠ 0 := by linarith
    field_simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
    exact mul_nonneg hκ (Real.rpow_nonneg (hδ.trans hx).le _)

lemma half_head_power {κ r q δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hq : r < q) :
    ∫⁻ x in Ioc 0 δ, ENNReal.ofReal (x ^ q) ∂halfMeasure κ r =
      ENNReal.ofReal (κ * δ ^ (q - r) / (q - r)) := by
  have ha : -1 < q - 1 - r := by linarith
  have hi : IntegrableOn (fun x : ℝ => κ * x ^ (q - 1 - r)) (Ioc 0 δ) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) ha).1).const_mul _
  rw [setLIntegral_halfMeasure κ r measurableSet_Ioc Ioc_subset_Ioi_self (by fun_prop)]
  have he : (∫⁻ x in Ioc 0 δ,
      ENNReal.ofReal (κ * x ^ (-1 - r)) * ENNReal.ofReal (x ^ q)) =
      ∫⁻ x in Ioc 0 δ, ENNReal.ofReal (κ * x ^ (q - 1 - r)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hκ (Real.rpow_nonneg hx.1.le _))]
    congr 1
    rw [mul_assoc, ← Real.rpow_add hx.1]
    congr 2
    ring
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hδ.le,
      integral_rpow (Or.inl ha), show q - 1 - r + 1 = q - r by ring,
      Real.zero_rpow (by linarith : q - r ≠ 0), sub_zero, mul_div_assoc]
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => ?_)
    exact mul_nonneg hκ (Real.rpow_nonneg hx.1.le _)

lemma half_tail_mass {κ r δ : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hδ : 0 < δ) :
    halfMeasure κ r (Ioi δ) = ENNReal.ofReal (κ * δ ^ (-r) / r) := by
  simpa using half_tail_power hκ hδ hr

lemma levyMeasure_restrict_positive (c r : ℝ) (skew : Bool) :
    (levyMeasure c r skew).restrict (Ioi 0) =
      halfMeasure (c * positiveWeight skew r) r := by
  rw [levyMeasure, restrict_withDensity measurableSet_Ioi, halfMeasure]
  apply withDensity_congr_ae
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
  change 0 < x at hx
  simp [levyDensity, hx, abs_of_pos hx]

end CriticalFK.P31
