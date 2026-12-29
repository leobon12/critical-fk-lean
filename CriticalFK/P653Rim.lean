import CriticalFK.S48DefsFan

/-! P653: deterministic tests for a negative jump to leave no inherited rim. -/
noncomputable section
open Set
open scoped Classical NNReal ENNReal
namespace CriticalFK.P653
open S48

lemma back_le_iff {R : Rim} (hR : 0 < R.rate) (q p : ℝ) :
    R.back q ≤ p ↔ q ≤ R.own p := by
  unfold Rim.back Rim.own
  calc
    q / R.rate + R.origin ≤ p ↔ q / R.rate ≤ p - R.origin := by
      constructor <;> intro h <;> linarith
    _ ↔ q ≤ (p - R.origin) * R.rate := div_le_iff₀ hR

lemma le_back_iff {R : Rim} (hR : 0 < R.rate) (p q : ℝ) :
    p ≤ R.back q ↔ R.own p ≤ q := by
  unfold Rim.back Rim.own
  calc
    p ≤ q / R.rate + R.origin ↔ p - R.origin ≤ q / R.rate := by
      constructor <;> intro h <;> linarith
    _ ↔ (p - R.origin) * R.rate ≤ q := le_div_iff₀ hR

/-- A right jump whose new height is beyond the eligible window is a birth. -/
theorem pass_right_fresh {R : Rim} (hR : 0 < R.rate) (v : S07.CornerPath)
    (t : ℝ≥0) (b : List ℕ)
    (h : R.own R.hi ≤ S07.sidePath v .left 0 + S07.sidePath v .right t) :
    R.pass v t .right b = Rim.whole b := by
  have hb := (le_back_iff hR _ _).mpr h
  have hn : ¬ max R.lo (R.back (S07.sidePath v .left 0 + S07.sidePath v .right t)) <
      min R.hi (R.back (S07.sidePath v .left 0 + lowest v .right t)) := by
    exact not_lt.mpr ((min_le_left _ _).trans (hb.trans (le_max_right _ _)))
  simpa only [Rim.pass] using ite_eq_right hn

/-- The symmetric test for a left jump. -/
theorem pass_left_fresh {R : Rim} (hR : 0 < R.rate) (v : S07.CornerPath)
    (t : ℝ≥0) (b : List ℕ)
    (h : S07.sidePath v .left 0 - S07.sidePath v .left t ≤ R.own R.lo) :
    R.pass v t .left b = Rim.whole b := by
  have hb := (back_le_iff hR _ _).mpr h
  have hn : ¬ max R.lo (R.back (S07.sidePath v .left 0 - lowest v .left t)) <
      min R.hi (R.back (S07.sidePath v .left 0 - S07.sidePath v .left t)) := by
    exact not_lt.mpr ((min_le_right _ _).trans (hb.trans (le_max_left _ _)))
  simpa only [Rim.pass] using ite_eq_right hn

/-- If the target lies in the upper half of a window at zero, a jump down to
at least the target height leaves none of that window. -/
theorem pass_right_fresh_of_upper_half {R : Rim} (hR : 0 < R.rate)
    (v : S07.CornerPath) (t : ℝ≥0) (b : List ℕ)
    (hlo : 0 ≤ R.own R.lo)
    (hmid : (R.own R.lo + R.own R.hi) / 2 ≤ S07.sidePath v .left 0)
    (ht : S07.sidePath v .left 0 ≤ S07.sidePath v .right t) :
    R.pass v t .right b = Rim.whole b := by
  apply pass_right_fresh hR v t b
  linarith

theorem pass_left_fresh_of_lower_half {R : Rim} (hR : 0 < R.rate)
    (v : S07.CornerPath) (t : ℝ≥0) (b : List ℕ)
    (hhi : R.own R.hi ≤ 1)
    (hmid : S07.sidePath v .left 0 ≤ (R.own R.lo + R.own R.hi) / 2)
    (ht : 1 - S07.sidePath v .left 0 ≤ S07.sidePath v .left t) :
    R.pass v t .left b = Rim.whole b := by
  apply pass_left_fresh hR v t b
  linarith

end CriticalFK.P653

#print axioms CriticalFK.P653.pass_right_fresh_of_upper_half
#print axioms CriticalFK.P653.pass_left_fresh_of_lower_half
