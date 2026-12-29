import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Analytic definitions for the corner generator, Lemma 5.1. -/

noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.F04

/-- Symmetric small-jump truncation of twice the killed one-coordinate
generator, at total perimeter one. The killing tail is integrated exactly. -/
def killedSideTruncation (k : ℕ) (l ε R : ℝ) : ℝ :=
  (∫ u in -l..-ε, (((1 + u) ^ k)⁻¹ - 1) / u ^ 2) +
  (∫ u in ε..R, (((1 + u) ^ k)⁻¹ - 1) / u ^ 2) - 1 / l

/-- Both cutoffs are removed independently, not just along a sequence. -/
def HasKilledSideGenerator (k : ℕ) (l a : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => killedSideTruncation k l p.1 p.2)
    ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 a)

def harmonicSideValue (l : ℝ) : ℝ :=
  2 * Real.log (l / (1 - l)) + 1 / (1 - l) - 1 / l

def driftSideValue (l : ℝ) : ℝ := Real.log (l / (1 - l)) - 1 / l

/-- The same integral at an arbitrary positive total perimeter `S`.
The term subtracted at the end is the entire killing tail. -/
def generalSideTruncation (k : ℕ) (S l ε R : ℝ) : ℝ :=
  (∫ u in -l..-ε, (((S + u) ^ k)⁻¹ - (S ^ k)⁻¹) / u ^ 2) +
  (∫ u in ε..R, (((S + u) ^ k)⁻¹ - (S ^ k)⁻¹) / u ^ 2) -
    (S ^ k)⁻¹ / l

/-- Generator with the paper's factor `1/2` in each Lévy density. -/
def HasCornerGenerator (k : ℕ) (x y a : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ =>
    (generalSideTruncation k (x + y) x p.1 p.2 +
      generalSideTruncation k (x + y) y p.1 p.2) / 2)
    ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 a)

end CriticalFK.F04
