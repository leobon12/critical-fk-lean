import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Bounded inverse calibration, p. 212. Input measures are distance laws on ℝ;
their probability and support properties are conclusions/explicit premises of
statements, never hidden in the definition of the root. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology Classical
namespace CriticalFK.S22

/-- Bounded distance response, with precisely the paper's tanh convention. -/
def calibrationResponse (μ : Measure ℝ) (a : ℝ) : ℝ :=
  ∫ y, Real.tanh (a * y) ∂μ

/-- Unique positive inverse when it exists; positive fallback at all other
indices, including one-vertex maps and the initial zero-log size unit. -/
def calibrationRoot (μ : Measure ℝ) (t : ℝ) : ℝ :=
  if h : ∃! a : ℝ, 0 < a ∧ calibrationResponse μ a = t
  then Classical.choose h.exists else 1

/-- Continuum target and the deterministic, everywhere defined sequence. -/
def calibratedSequence (μ : ℕ → Measure ℝ) (ν : Measure ℝ) : ℕ → ℝ :=
  fun n => calibrationRoot (μ n) (calibrationResponse ν 1)

/-- Embedded distance graph on a general space; no sphere is redefined. -/
def distanceGraph {S : Type*} (D : S → S → ℝ) : Set (S × S × ℝ) :=
  {p | p.2.2 = D p.1 p.2.1}

/-- All ordered vertex pairs, including repeated vertices. -/
def finiteDistanceGraph {S V : Type*} (e : V → S) (d : V → V → ℝ) :
    Set (S × S × ℝ) :=
  Set.range fun uv : V × V => (e uv.1, e uv.2, d uv.1 uv.2)

/-- Rescale only the distance coordinate. -/
def rescaleGraph {S : Type*} (a : ℝ) (K : Set (S × S × ℝ)) : Set (S × S × ℝ) :=
  (fun p : S × S × ℝ => (p.1, p.2.1, a * p.2.2)) '' K

example (a : ℝ) : calibrationResponse (Measure.dirac 0) a = 0 := by
  simp [calibrationResponse]
theorem calibrationRoot_fallback (μ : Measure ℝ) (t : ℝ)
    (h : ¬ ∃! a : ℝ, 0 < a ∧ calibrationResponse μ a = t) :
    calibrationRoot μ t = 1 := by simp [calibrationRoot, h]
example (μ : ℕ → Measure ℝ) (ν : Measure ℝ) (n : ℕ) :
    calibratedSequence μ ν n = calibrationRoot (μ n) (calibrationResponse ν 1) := rfl
example {S : Type*} (D : S → S → ℝ) (x y : S) :
    (x, y, D x y) ∈ distanceGraph D := rfl
example {S V : Type*} (e : V → S) (d : V → V → ℝ) (u v : V) :
    (e u, e v, d u v) ∈ finiteDistanceGraph e d := ⟨(u, v), rfl⟩
example {S : Type*} (K : Set (S × S × ℝ)) : rescaleGraph 1 K = K := by
  simp [rescaleGraph]

end CriticalFK.S22
