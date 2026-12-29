import CriticalFK.F10RawTails
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Absolute summability of the signed tail imbalance. -/
noncomputable section
open scoped BigOperators
namespace CriticalFK.F10

def rawDriftPair (n : ℕ) : ℝ :=
  (n : ℝ) * ((rawWeight (n : ℤ)).toReal - (rawWeight (-(n : ℤ))).toReal)

theorem rawDriftPair_summable : Summable rawDriftPair := by
  apply (summable_nat_add_iff (f := rawDriftPair) 2).mp
  convert! rawWeight_asymmetry_summable using 1
  funext n
  simp only [rawDriftPair, Nat.cast_add, Nat.cast_ofNat, neg_add, sub_eq_add_neg]

theorem rawDriftPair_norm_summable : Summable (fun n => |rawDriftPair n|) := by
  simpa only [Real.norm_eq_abs] using rawDriftPair_summable.norm

def rawDriftBound : ℝ := 1 + ∑' n, |rawDriftPair n|

theorem rawDriftBound_pos : 0 < rawDriftBound := by
  have h : 0 ≤ ∑' n, |rawDriftPair n| := tsum_nonneg (fun n => abs_nonneg _)
  unfold rawDriftBound
  linarith

theorem rawDriftPair_sum_abs_le (I : Finset ℕ) :
    |∑ n ∈ I, rawDriftPair n| ≤ rawDriftBound := by
  calc
    _ ≤ ∑ n ∈ I, |rawDriftPair n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑' n, |rawDriftPair n| :=
      Summable.sum_le_tsum I (fun _ _ => abs_nonneg _) rawDriftPair_norm_summable
    _ ≤ rawDriftBound := by unfold rawDriftBound; linarith

theorem rawWeight_firstMoment_asymmetry_summable :
    Summable (fun n : ℕ => (n : ℝ) *
      |(rawWeight (n : ℤ)).toReal - (rawWeight (-(n : ℤ))).toReal|) := by
  simpa [rawDriftPair, abs_mul] using
    rawDriftPair_norm_summable

end CriticalFK.F10
