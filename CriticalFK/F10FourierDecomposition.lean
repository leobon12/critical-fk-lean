import CriticalFK.F10WordCharacteristic
import CriticalFK.F10RawRealLaw
import CriticalFK.F10DiskFixedPoint

/-! Quantitative Fourier cancellation from an atom and the cosine defect. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CriticalFK.F10

def rawFourierTerm (t : ℝ) (z : ℤ) : ℂ :=
  ((rawWeight z).toReal : ℂ) * Complex.exp (((t * (z : ℝ) : ℝ) : ℂ) * Complex.I)

theorem rawFourierTerm_norm (t : ℝ) (z : ℤ) :
    ‖rawFourierTerm t z‖ = (rawWeight z).toReal := by
  rw [rawFourierTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem rawFourierTerm_summable (t : ℝ) : Summable (rawFourierTerm t) := by
  apply Summable.of_norm_bounded rawWeight_real_summable
  intro z
  rw [rawFourierTerm_norm]

theorem raw_charFun_eq_tsum (t : ℝ) :
    charFun (latticeLaw rawPMF) t = ∑' z : ℤ, rawFourierTerm t z := by
  rw [charFun_apply_real, latticeLaw, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hi : Integrable (fun z : ℤ => Complex.exp (((t * (z : ℝ) : ℝ) : ℂ) * Complex.I))
      rawPMF.toMeasure := by
    apply (integrable_const (1 : ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by rw [Complex.norm_exp_ofReal_mul_I])
  simp only [← Complex.ofReal_mul]
  rw [PMF.integral_eq_tsum rawPMF _ hi]
  apply tsum_congr
  intro z
  simp [rawFourierTerm, rawPMF, Complex.real_smul, Complex.ofReal_mul]
  rfl

theorem raw_cosine_summable (t : ℝ) :
    Summable (fun z : ℤ => (rawWeight z).toReal * Real.cos (t * z)) := by
  have h := Complex.hasSum_re (rawFourierTerm_summable t).hasSum
  simpa [rawFourierTerm, Complex.mul_re, Complex.exp_re] using h.summable

theorem raw_charFun_re (t : ℝ) :
    (charFun (latticeLaw rawPMF) t).re =
      ∑' z : ℤ, (rawWeight z).toReal * Real.cos (t * z) := by
  rw [raw_charFun_eq_tsum, Complex.re_tsum (rawFourierTerm_summable t)]
  apply tsum_congr
  intro z
  simp [rawFourierTerm, Complex.mul_re, Complex.exp_re]

theorem raw_cosine_defect_summable (t : ℝ) :
    Summable (fun z : ℤ => (rawWeight z).toReal * (1 - Real.cos (t * z))) := by
  simpa only [mul_sub, mul_one] using rawWeight_real_summable.sub (raw_cosine_summable t)

theorem raw_charFun_defect (t : ℝ) :
    1 - (charFun (latticeLaw rawPMF) t).re =
      ∑' z : ℤ, (rawWeight z).toReal * (1 - Real.cos (t * z)) := by
  simp only [mul_sub, mul_one]
  rw [Summable.tsum_sub rawWeight_real_summable (raw_cosine_summable t),
    rawWeight_real_sum, raw_charFun_re]

theorem raw_charFun_without_zero_norm (t : ℝ) :
    ‖charFun (latticeLaw rawPMF) t - ((rawWeight 0).toReal : ℂ)‖ ≤ 1 - (rawWeight 0).toReal := by
  have hc := (rawFourierTerm_summable t).tsum_eq_add_tsum_ite 0
  have hr := rawWeight_real_summable.tsum_eq_add_tsum_ite 0
  rw [rawWeight_real_sum] at hr
  have hs : Summable (fun z : ℤ => if z = 0 then (0 : ℂ) else rawFourierTerm t z) := by
    apply Summable.of_norm_bounded rawWeight_real_summable
    intro z
    split_ifs <;> simp [rawFourierTerm_norm, ENNReal.toReal_nonneg]
  have hzero : rawFourierTerm t 0 = ((rawWeight 0).toReal : ℂ) := by simp [rawFourierTerm]
  rw [raw_charFun_eq_tsum, hc, hzero, add_sub_cancel_left]
  have hn := norm_tsum_le_tsum_norm hs.norm
  have he : (∑' z : ℤ, ‖if z = 0 then (0 : ℂ) else rawFourierTerm t z‖) =
      ∑' z : ℤ, if z = 0 then (0 : ℝ) else (rawWeight z).toReal := by
    apply tsum_congr
    intro z
    split_ifs <;> simp [rawFourierTerm_norm]
  rw [he] at hn
  linarith

theorem raw_charFun_norm_square (t : ℝ) :
    ‖charFun (latticeLaw rawPMF) t‖ ^ 2 ≤
      1 - 2 * (rawWeight 0).toReal * (1 - (charFun (latticeLaw rawPMF) t).re) := by
  have h := raw_charFun_without_zero_norm t
  have hsq := sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg _) h) |>.mpr h
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hsq
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

theorem rawWeight_nonnegative_lower (n : ℕ) :
    (1 / 4 : ℝ≥0∞) * (1 / 2) ^ (n + 2) ≤ rawWeight (n : ℤ) := by
  have hn : ¬(n : ℤ) ≤ -2 := by omega
  rw [rawWeight, if_neg hn]
  apply mul_le_mul' le_rfl
  have h := ENNReal.le_tsum (f := fun l : ℕ =>
      (Nat.choose (((n : ℤ) + 1).toNat + l) l : ℝ≥0∞) *
        (1 / 2) ^ (((n : ℤ) + 1).toNat + l + 1) * diskCoeff l) 0
  simpa [diskCoeff_zero, ← Int.natCast_add] using h

theorem rawWeight_zero_pos : 0 < (rawWeight 0).toReal := by
  apply ENNReal.toReal_pos (ne_of_gt _) (rawWeight_ne_top _)
  exact lt_of_lt_of_le (by norm_num [pow_succ] : (0 : ℝ≥0∞) < (1 / 4) * (1 / 2) ^ (0 + 2))
    (rawWeight_nonnegative_lower 0)

theorem rawWeight_one_pos : 0 < (rawWeight 1).toReal := by
  apply ENNReal.toReal_pos (ne_of_gt _) (rawWeight_ne_top _)
  exact lt_of_lt_of_le (by norm_num [pow_succ] : (0 : ℝ≥0∞) < (1 / 4) * (1 / 2) ^ (1 + 2))
    (rawWeight_nonnegative_lower 1)

end CriticalFK.F10
