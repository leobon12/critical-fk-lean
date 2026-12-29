import CriticalFK.S04DefsEstimates

noncomputable section
open MeasureTheory Set IGBlueprint
namespace CriticalFK.S04

/-- Critical derivative boundary test, on an even field whose circles are
semicircles of its upper restriction. This is a real tested integral, so
the signed finite-cutoff density is not falsely made a positive measure. -/
def boundaryDerivativePair {U : Window} (h : Fld U) (ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x * (2 * Real.log (1/ε) - quantumCircle h (x:ℂ) ε) * ε *
    Real.exp (quantumCircle h (x:ℂ) ε)

example {U : Window} (h : Fld U) (ε : ℝ) : boundaryDerivativePair h ε (fun _ => 0) = 0 := by
  simp [boundaryDerivativePair]
end CriticalFK.S04
