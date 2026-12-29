import CriticalFK.ST4Convergence
import CriticalFK.S22StatementsCalibration

/-! Index and scalar adapters. These use the owners' observables unchanged. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace CriticalFK.I01

/-- Natural index k denotes positive edge count k+1. -/
def positiveScales (a : ℕ → ℝ) : ST4.Scales :=
  fun n => (a ((n : ℕ) - 1)).toNNReal

@[simp] theorem positiveScales_size (a : ℕ → ℝ) (k : ℕ) :
    positiveScales a (ST4.size k) = (a k).toNNReal := by
  simp [positiveScales, ST4.size]

end CriticalFK.I01
