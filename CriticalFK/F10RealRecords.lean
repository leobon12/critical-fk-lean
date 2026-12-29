import CriticalFK.F10RecordBound
import CriticalFK.F10Normalization
import Mathlib.Algebra.Order.Floor.Ring

/-! Real target intervals and the assembly from eventual superharmonicity. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem recordMass_le_one (x w : ℝ) : recordMass x w ≤ 1 := by
  apply iSup_le
  intro n
  exact wordMass_le_one rawWeight rawWeight_sum n _

theorem recordMass_mono_interval {x w y v : ℝ}
    (hlo : y - v ≤ x - w) (hhi : x + w ≤ y + v) :
    recordMass x w ≤ recordMass y v := by
  apply iSup_mono
  intro n
  apply wordMass_mono
  rintro u ⟨t, ht0, htn, hrecord, hl, hr⟩
  exact ⟨t, ht0, htn, hrecord, hlo.trans hl, hr.trans hhi⟩

theorem recordMass_round (x w : ℝ) :
    recordMass x w ≤ recordMass (Int.floor x) (Int.ceil w + 1 : ℤ) := by
  have hx0 := Int.floor_le x
  have hx1 := Int.lt_floor_add_one x
  have hw0 := Int.le_ceil w
  apply recordMass_mono_interval <;> push_cast <;> linarith

theorem rounded_record_parameters {x w : ℝ} (hw : 3 ≤ w) (hx : 8 * w < x) :
    (1 : ℤ) ≤ Int.ceil w + 1 ∧
      4 * (Int.ceil w + 1) ≤ Int.floor x ∧
      3 * (((Int.ceil w + 1 : ℤ) : ℝ) / (Int.floor x : ℝ)) ≤ 8 * (w / x) := by
  have hx0 := Int.floor_le x
  have hx1 := Int.lt_floor_add_one x
  have hw0 := Int.le_ceil w
  have hw1 := Int.ceil_lt_add_one w
  have hww : ((Int.ceil w + 1 : ℤ) : ℝ) ≤ 2 * w := by push_cast; linarith
  have hxx : 3 * x ≤ 4 * (Int.floor x : ℝ) := by linarith
  have hwp : 0 < w := by linarith
  have hxp : 0 < x := by linarith
  have hfp : 0 < (Int.floor x : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ((Int.ceil w + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : 4 * (((Int.ceil w + 1 : ℤ) : ℝ)) ≤ (Int.floor x : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hfp hxp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hww) hxp.le,
      mul_nonneg hwp.le (sub_nonneg.mpr hxx)]

/-- Real-width version of the single-record estimate. Only the remaining
analytic barrier assertion is an input; increment normalization is proved. -/
theorem descending_record_bound_from_eventual_superharmonic
    {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hsuper : ∃ S : ℤ, 1 ≤ S ∧ ∀ s : ℤ, S ≤ s →
      (∑' z : ℤ, rawWeight z * recordBarrier lambda (s + z)) ≤ recordBarrier lambda s) :
    ∃ C W : ℝ, 0 < C ∧ 1 ≤ W ∧ ∀ x w : ℝ, W ≤ w → 4 * w ≤ x →
      recordMass x w ≤ ENNReal.ofReal (C * (w / x) ^ lambda) := by
  obtain ⟨S, hS, hsuper⟩ := hsuper
  refine ⟨8 ^ lambda, max 3 (S : ℝ), Real.rpow_pos_of_pos (by norm_num) _,
    (by simp), ?_⟩
  intro x w hw hx
  have hw3 : 3 ≤ w := (le_max_left _ _).trans hw
  have hwS : (S : ℝ) ≤ w := (le_max_right _ _).trans hw
  have hwp : 0 < w := by linarith
  have hxp : 0 < x := by linarith
  by_cases hnear : x ≤ 8 * w
  · apply (recordMass_le_one x w).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.mul_rpow (by norm_num) (div_nonneg hwp.le hxp.le)]
    calc
      (1 : ℝ) = (1 : ℝ) ^ lambda := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by
        rw [← mul_div_assoc, le_div_iff₀ hxp]
        simpa using hnear) hlambda
  · have hfar : 8 * w < x := lt_of_not_ge hnear
    obtain ⟨hwI, hxI, hratio⟩ := rounded_record_parameters hw3 hfar
    apply (recordMass_round x w).trans
    apply (descending_record_bound_of_superharmonic rawWeight_sum hlambda hwI hxI ?_).trans
    · apply ENNReal.ofReal_le_ofReal
      have hwI' : (0 : ℝ) ≤ ((Int.ceil w + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ Int.ceil w + 1)
      have hxI' : (0 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast (by omega : 0 ≤ Int.floor x)
      rw [← Real.mul_rpow (by norm_num) (div_nonneg hwI' hxI'),
        ← Real.mul_rpow (by norm_num) (div_nonneg hwp.le hxp.le)]
      exact Real.rpow_le_rpow (by positivity) hratio hlambda
    · intro s hs
      apply hsuper s
      have hceil := Int.le_ceil w
      have : (S : ℝ) ≤ ((2 * (Int.ceil w + 1) : ℤ) : ℝ) := by push_cast; linarith
      have : S ≤ 2 * (Int.ceil w + 1) := by exact_mod_cast this
      omega

end CriticalFK.F10
