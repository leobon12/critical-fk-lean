import CriticalFK.P1167Plan
import CriticalFK.P1223Limit
import CriticalFK.P1223Moment

/-! P1223: the free field with zero boundary values is regular on thin boxes. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1223
open S10

theorem sw_pos (n : ℕ) : 0 < sleeveWidth n := by unfold sleeveWidth; positivity

theorem sw_eq (n : ℕ) : sleeveWidth n = 1 / 4 * (1 / 2) ^ n := by
  rw [sleeveWidth, zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, one_div_pow]
  norm_num
  ring

theorem sw_le_one (n : ℕ) : sleeveWidth n ≤ 1 := by
  rw [sw_eq]
  have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem summable_sqrt_sw : Summable fun n => Real.sqrt (sleeveWidth n) := by
  have h : (fun n => Real.sqrt (sleeveWidth n)) =
      fun n => Real.sqrt (1 / 4) * Real.sqrt (1 / 2) ^ n := by
    funext n
    rw [sw_eq, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((1 / 2) ^ n), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ), Real.rpow_mul (by norm_num),
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [h]
  exact (summable_geometric_of_lt_one (Real.sqrt_nonneg _)
    ((Real.sqrt_lt' one_pos).2 (by norm_num))).mul_left _

/-- The normalised random bound. -/
def y (N n : ℕ) (k : HField) : ℝ≥0∞ := Y (sw_pos n) N k / ENNReal.ofReal (sleeveWidth n ^ 2)

theorem measurable_y (N n : ℕ) : Measurable (y N n) := (measurable_Y _ N).div_const _

theorem lintegral_y_le (N n : ℕ) : ∫⁻ k, y N n k ∂gffLaw hWin (fun _ => 0) ≤
    ENNReal.ofReal (cN N * Real.sqrt (sleeveWidth n)) := by
  have hw := sw_pos n
  have h2 : 0 < sleeveWidth n ^ 2 := by positivity
  simp only [y, div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_Y _ N), ← div_eq_mul_inv]
  refine (ENNReal.div_le_div_right (lintegral_Y_le hw N) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos h2]
  congr 1
  have e : Real.sqrt (sleeveWidth n ^ 3) = sleeveWidth n * Real.sqrt (sleeveWidth n) := by
    rw [show sleeveWidth n ^ 3 = sleeveWidth n ^ 2 * sleeveWidth n by ring,
      Real.sqrt_mul h2.le, Real.sqrt_sq hw.le]
  rw [e]
  field_simp

/-- The good event. -/
def good : Set HField := {k | ∀ N, ∑' n, y N n k ≠ ∞}

theorem measurable_good : MeasurableSet good := by
  rw [show good = ⋂ N, {k | ∑' n, y N n k ≠ ∞} by ext k; simp [good]]
  exact MeasurableSet.iInter fun N =>
    (Measurable.ennreal_tsum fun n => measurable_y N n) (measurableSet_singleton _).compl

theorem ae_good : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), k ∈ good := by
  refine ae_all_iff.2 fun N => ?_
  refine (ae_lt_top (Measurable.ennreal_tsum fun n => measurable_y N n) ?_).mono
    fun k hk => hk.ne
  rw [lintegral_tsum fun n => (measurable_y N n).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => lintegral_y_le N n)
  exact (summable_sqrt_sw.mul_left (cN N)).tsum_ofReal_ne_top

theorem thinBound_good {k : HField} (hk : k ∈ good) : P1167.ThinBound k := by
  intro N
  refine ⟨fun n => (y N n k).toReal, ?_, fun n χ hχ M hM => ?_⟩
  · exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hk N))
  · have hw := sw_pos n
    have h2 : 0 < sleeveWidth n ^ 2 := by positivity
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hy : y N n k ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top (hk N) n
    have hY : Y hw N k = ENNReal.ofReal (sleeveWidth n ^ 2) * y N n k :=
      (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top).symm
    have h : ‖k χ‖ₑ ≤ ENNReal.ofReal M * Y hw N k := limit_bound hw (sw_le_one n) N k χ hχ hM
    rw [hY] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy)) h
    rw [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hM0, ENNReal.toReal_ofReal h2.le, ← mul_assoc] at h'
    exact h'

/-- **The target**: one Borel event of full measure with the thin bound. -/
theorem Gap1_of : CriticalFK.P1167.Gap1 :=
  ⟨good, measurable_good, ae_good, fun _ hk => thinBound_good hk⟩

#print axioms Gap1_of

end CriticalFK.P1223
