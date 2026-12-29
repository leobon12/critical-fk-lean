import CriticalFK.P163FinitePath
import CriticalFK.P161Peel
import CriticalFK.P162Reference
import CriticalFK.S08StatementsCauchy

/-! A bounded expected number of positive reference jumps in a fixed size
window. Only the finite-window intensity clause of L5.10e is required. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma rawMove_apply (A : Set RawMove) :
    rawMoveLaw S03.cStar S03.f S03.gTilde A =
      ∑' x : RawMove, if x ∈ A then ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde x.2) else 0 := by
  rw [rawMoveLaw, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun x => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hx : x ∈ A <;> simp [hx, moveWeight]

lemma rawMove_two_sides (A : Set ℤ) :
    rawMoveLaw S03.cStar S03.f S03.gTilde {x | x.2 ∈ A} =
      2 * rawMoveLaw S03.cStar S03.f S03.gTilde {x | x.1 = .left ∧ x.2 ∈ A} := by
  rw [rawMove_apply, rawMove_apply]
  simp only [ENNReal.tsum_prod', P161.tsum_side]
  simp [two_mul]

theorem reference_count_bound (h1 : S08.E5_1) (h2 : S08.L5_10e)
    {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) (ht : Tendsto P atTop atTop)
    (h : ℝ≥0) {a d : ℝ} (ha : 0 < a) (had : a < d) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ n in atTop,
      (⌊F05.peelingTime (P n) * (h : ℝ)⌋₊ : ℝ≥0∞) *
        rawMoveLaw S03.cStar S03.f S03.gTilde {x | (x.2 : ℝ) / P n ∈ Ioo a d} ≤ D := by
  have := P162.rawMove_probability h1
  let L : ℝ := ∫ x in Ioo a d, 1 / (2 * x ^ 2)
  let K : ℝ := |L| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hc := (h2.2.2.2.2.2.1 a d ha had).comp ht
  have hbound : ∀ᶠ n in atTop, F05.peelingTime (P n) *
      (rawMoveLaw S03.cStar S03.f S03.gTilde
        {x | x.1 = .left ∧ (x.2 : ℝ) / P n ∈ Ioo a d}).toReal ≤ K := by
    exact hc.eventually_le_const (show L < K by dsimp [K]; linarith [le_abs_self L])
  refine ⟨ENNReal.ofReal (2 * (h : ℝ) * K), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hbound] with n hn
  have hs := rawMove_two_sides {j | (j : ℝ) / P n ∈ Ioo a d}
  change rawMoveLaw S03.cStar S03.f S03.gTilde {x | (x.2 : ℝ) / P n ∈ Ioo a d} = _ at hs
  rw [hs]
  let m := rawMoveLaw S03.cStar S03.f S03.gTilde
    {x | x.1 = .left ∧ (x.2 : ℝ) / P n ∈ Ioo a d}
  change (⌊F05.peelingTime (P n) * (h : ℝ)⌋₊ : ℝ≥0∞) * (2 * m) ≤ _
  have hm : m ≠ ⊤ := measure_ne_top _ _
  have he : (⌊F05.peelingTime (P n) * (h : ℝ)⌋₊ : ℝ≥0∞) * (2 * m) =
      ENNReal.ofReal ((⌊F05.peelingTime (P n) * (h : ℝ)⌋₊ : ℝ) * (2 * m.toReal)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hm]
    norm_num
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hf := Nat.floor_le (mul_nonneg (clock_pos (hP n)).le h.coe_nonneg)
  have hm0 : 0 ≤ m.toReal := ENNReal.toReal_nonneg
  have hh0 : 0 ≤ (h : ℝ) := h.coe_nonneg
  dsimp only [m] at *
  nlinarith [mul_le_mul_of_nonneg_right hf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm0),
    mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hh0)]

#print axioms reference_count_bound
end CriticalFK.P163
