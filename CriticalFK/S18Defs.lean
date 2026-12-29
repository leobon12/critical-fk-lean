import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-! The objects owned by S18. Comparisons and winding-cost laws are supplied by
their owners; in particular these definitions do not create a second path space,
certificate infimum, or reference experiment. All infima are extended-valued. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace CriticalFK.S18

/-- p.157: deterministic optimum of the measure-class upper comparison predicate. -/
def upperOptimum (upper : ℝ≥0∞ → Prop) : ℝ≥0∞ := sInf {C | upper C}

/-- p.157: deterministic optimum of the measure-class lower comparison predicate. -/
def lowerOptimum (lower : ℝ≥0∞ → Prop) : ℝ≥0∞ := sSup {c | lower c}

/-- Apply an owner's samplewise assertion throughout a specified measure class.
The almost-everywhere assertion includes ALL tests inside its quantifier. -/
def throughout {Ω : Type*} [MeasurableSpace Ω] (laws : Set (Measure Ω))
    (assertion : ℝ≥0∞ → Ω → Prop) (a : ℝ≥0∞) : Prop :=
  ∀ μ ∈ laws, ∀ᵐ ω ∂μ, assertion a ω

/-- D9.1: integer offsets include the forward offsets needed by the bootstrap. -/
def weight (ξ : ℝ) (i : ℤ) : ℝ := (2 : ℝ) ^ (-ξ * (i : ℝ))

/-- Total extended high quantile of the raw winding-cost distribution.
No measurability of a map is hidden in a pushforward operation here. -/
def windingQuantile (ν : Measure ℝ≥0∞) (ε : ℝ) : ℝ≥0∞ :=
  sInf {t | ENNReal.ofReal (1 - ε) ≤ ν (Iic t)}

/-- A_N (p.157): the positive finite high quantile, with a total fallback.
That the fallback is unused for the actual winding law is a separate obligation. -/
def A (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ) (N : ℕ) : ℝ :=
  let q := windingQuantile (ν N) ε
  if 0 < q ∧ q < ∞ then q.toReal else 1

/-- Clamp the dyadic index at zero. This fixes the small-P extension in P9.9. -/
def dyadicIndex (P : ℝ) : ℕ := (Int.floor (Real.log P / Real.log 2)).toNat

/-- P9.9: B is the dyadic step extension of A, constant below the first band. -/
def B (ν : ℕ → Measure ℝ≥0∞) (ε P : ℝ) : ℝ := A ν ε (dyadicIndex P)

/-- The same extension for a general deterministic positive quantile sequence. -/
def scale (a : ℕ → ℝ) (P : ℝ) : ℝ := a (dyadicIndex P)

/-- Fixed backward or forward quantile/denominator ratio. The integer index is
clamped only at finite initial terms; all extraction uses have j_k → ∞. -/
def offsetRatio (a : ℕ → ℝ) (j : ℕ → ℕ) (T : ℕ → ℝ)
    (ξ : ℝ) (r : ℤ) (k : ℕ) : ℝ :=
  a (((j k : ℤ) - r).toNat) / (T k * weight ξ r)

theorem upperOptimum_empty : upperOptimum (fun _ => False) = ∞ := by
  simp [upperOptimum]

theorem lowerOptimum_empty : lowerOptimum (fun _ => False) = 0 := by
  simp [lowerOptimum]

theorem upperOptimum_threshold (a : ℝ≥0∞) :
    upperOptimum (fun C => a ≤ C) = a := by
  exact csInf_Ici

theorem lowerOptimum_threshold (a : ℝ≥0∞) :
    lowerOptimum (fun c => c ≤ a) = a := by
  exact csSup_Iic

theorem weight_zero (ξ : ℝ) : weight ξ 0 = 1 := by simp [weight]

theorem A_pos (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ) (N : ℕ) : 0 < A ν ε N := by
  dsimp only [A]
  split_ifs with h
  · exact ENNReal.toReal_pos (ne_of_gt h.1) (ne_of_lt h.2)
  · norm_num

theorem dyadicIndex_one : dyadicIndex 1 = 0 := by simp [dyadicIndex]

theorem scale_one (a : ℕ → ℝ) : scale a 1 = a 0 := by simp [scale, dyadicIndex_one]

theorem B_pos (ν : ℕ → Measure ℝ≥0∞) (ε P : ℝ) : 0 < B ν ε P := A_pos ..

theorem B_eq_scale (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ) :
    B ν ε = scale (A ν ε) := rfl

theorem offsetRatio_zero (a : ℕ → ℝ) (j : ℕ → ℕ) (T : ℕ → ℝ)
    (ξ : ℝ) (k : ℕ) : offsetRatio a j T ξ 0 k = a (j k) / T k := by
  simp [offsetRatio, weight_zero]

end CriticalFK.S18
