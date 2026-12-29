import CriticalFK.S09DefsTracking
import CriticalFK.S09StatementsLabels

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- U5.14a, p.77: weak nonnegative survival, including inactive-coordinate
zero increments. Success is bounded UNCONDITIONALLY; no independence of
duration and success is assumed. from: E5_1, L5_10, X_Spitzer. -/
def U5_14a : Prop :=
  (∀ η > 0, ∃ C > 0, ∀ a : F14.Side, ∀ n : ℕ, 1 ≤ n →
    (rawCriticalWordLaw n {w | survivesAtTop w a}).toReal ≤
      C * Real.rpow n (-(1 / 2 : ℝ) + η)) ∧
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ a : F14.Side,
    (∑' n : ℕ, rawCriticalWordLaw (n + 1) {w |
      rawCoordinate w a (n + 1) = -1 ∧
      ∀ k ≤ n, 0 ≤ rawCoordinate w a k}) ≤ ENNReal.ofReal (1 - c)

/-- U5.14b, p.77: the maximum TOTAL completed-switch duration over all
starts and either top is negligible on each surviving compact test. This is
the repaired uniform statement, including jump endpoints (R3).
from: U5_14a, L5_5, L5_10. -/
def U5_14b : Prop :=
  ∀ (P : ℕ → ℝ) (b : ℕ → S08.SideLengths) (z : ℝ × ℝ),
    S08.ConvergingStarts P b z →
    ∀ (H : ℝ≥0) (a M ε : ℝ), 0 < H → 0 < a → a < M → 0 < ε →
      Tendsto (fun n =>
        compactWordLaw (P n) (b n) ⌈(H : ℝ) * F05.peelingTime (P n)⌉₊
          {w | S08.CompactSurvival H a M
              (S08.scaledWordPath (P n)
                ((b n).left / P n, (b n).right / P n) w) ∧
            longSwitchString w (ε * F05.peelingTime (P n))}) atTop (𝓝 0)

/-- General weak Sparre–Andersen–Spitzer identity used in U5.14a. Atoms at
zero are retained and inequalities are ≥ on BOTH sides.
from: X_Spitzer (to be proved, not an imported assumption). -/
def WeakSpitzer : Prop :=
  ∀ p : PMF ℤ, ∀ z : ℝ, 0 ≤ z → z < 1 →
    (∑' n : ℕ, z ^ n *
      (F05.wordMeasure p n {w | ∀ k ≤ n, 0 ≤ F05.wordPrefix w k}).toReal) =
      Real.exp (∑' k : ℕ, z ^ (k + 1) / (k + 1) *
        ((F05.walkLaw p (k + 1)).toMeasure {x | 0 ≤ x}).toReal)

end CriticalFK.S09
