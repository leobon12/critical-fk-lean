import CriticalFK.P1361Outline

/-! Uniform comparison of the disk-volume unit with the sphere-area unit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1361

theorem volume_unit_le {B P : ℝ} {k : ℕ} (hB : 1 ≤ B) (hP : 1 < P)
    (hk : Real.exp 1 ≤ (k : ℝ)) (hmax : (k : ℝ) ≤ B * P) :
    (Real.log P) ^ 2 / P ^ 2 ≤ B ^ 2 * S03.v k := by
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  have hk0 : 0 < (k : ℝ) := (Real.exp_pos 1).trans_le hk
  have hm := Real.log_div_self_antitoneOn hk (hk.trans hmax) hmax
  have hPP : P ≤ B * P := le_mul_of_one_le_left hP0.le hB
  have hr : Real.log P / P ≤ B * (Real.log (k : ℝ) / k) := by
    calc _ ≤ Real.log (B * P) / P :=
        div_le_div_of_nonneg_right (Real.log_le_log hP0 hPP) hP0.le
      _ = B * (Real.log (B * P) / (B * P)) := by field_simp
      _ ≤ B * (Real.log (k : ℝ) / k) := mul_le_mul_of_nonneg_left hm hB0.le
  have hs := pow_le_pow_left₀ (div_nonneg (Real.log_pos hP).le hP0.le) hr 2
  simpa only [div_pow, mul_pow, S03.v] using hs

theorem volume_bound {A B P : ℝ} {k : ℕ} (D : S03.Disk k)
    (hB : 1 ≤ B) (hP : 1 < P) (hk : Real.exp 1 ≤ (k : ℝ))
    (hmax : (k : ℝ) ≤ B * P) (hD : S03.v k * S03.diskVolume D ≤ A) :
    (S03.diskVolume D : ℝ) ≤ A * B ^ 2 * P ^ 2 / (Real.log P) ^ 2 := by
  have hs := mul_le_mul_of_nonneg_right (volume_unit_le hB hP hk hmax)
    (Nat.cast_nonneg (S03.diskVolume D) : (0 : ℝ) ≤ _)
  have ht : (S03.diskVolume D : ℝ) * (Real.log P) ^ 2 / P ^ 2 ≤ B ^ 2 * A := by
    calc _ = ((Real.log P) ^ 2 / P ^ 2) * S03.diskVolume D := by ring
      _ ≤ B ^ 2 * (S03.v k * S03.diskVolume D) := by nlinarith only [hs]
      _ ≤ B ^ 2 * A := mul_le_mul_of_nonneg_left hD (sq_nonneg B)
  have hP2 : 0 < P ^ 2 := sq_pos_of_pos (lt_trans zero_lt_one hP)
  have hl2 : 0 < (Real.log P) ^ 2 := sq_pos_of_pos (Real.log_pos hP)
  apply (le_div_iff₀ hl2).mpr
  have ht' := (div_le_iff₀ hP2).mp ht
  nlinarith only [ht']

theorem log_sq_le : ∀ᶠ P : ℝ in atTop, (Real.log P) ^ 2 ≤ P := by
  have ht := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_two, Real.rpow_one] at ht
  filter_upwards [ht.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with P hP hP0
  simpa using (div_le_iff₀ hP0).mp hP

theorem code_localized {A B P : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hP : 1 < P)
    (hlog : (Real.log P) ^ 2 ≤ P) (c : P191.CutCode)
    (hk : Real.exp 1 ≤ (c.1.1 : ℝ)) (hl : Real.exp 1 ≤ (c.1.2 : ℝ))
    (hkP : (c.1.1 : ℝ) ≤ B * P) (hlP : (c.1.2 : ℝ) ≤ B * P)
    (hD : S03.v c.1.1 * S03.diskVolume c.2.2.1 ≤ A)
    (hE : S03.v c.1.2 * S03.diskVolume c.2.2.2 ≤ A) :
    CodeLocalized (A * B ^ 2 + B) P c := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hl2 : 0 < (Real.log P) ^ 2 := sq_pos_of_pos (Real.log_pos hP)
  have hD' := volume_bound c.2.2.1 hB hP hk hkP hD
  have hE' := volume_bound c.2.2.2 hB hP hl hlP hE
  have hlin : B * P ≤ B * P ^ 2 / (Real.log P) ^ 2 := by
    apply (le_div_iff₀ hl2).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg hB0 hP0.le)]
  refine ⟨?_, hkP.trans ?_, hlP.trans ?_⟩
  · unfold codeArea P1177.areaCutoff
    have he : (A * B ^ 2 + B) * P ^ 2 / (Real.log P) ^ 2 =
        A * B ^ 2 * P ^ 2 / (Real.log P) ^ 2 + B * P ^ 2 / (Real.log P) ^ 2 := by ring
    rw [he]
    linarith only [hD', hE', hkP, hlP, hlin]
  all_goals nlinarith [mul_nonneg (mul_nonneg hA0 (sq_nonneg B)) hP0.le]

end CriticalFK.P1361

#print axioms CriticalFK.P1361.code_localized
