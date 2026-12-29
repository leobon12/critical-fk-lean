import CriticalFK.S10DefsObservations
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def NormalizedTest (φ : PlaneTest) : Prop :=
  tsupport φ ⊆ Metric.closedBall 0 1 ∧
  ∀ z : ℂ, |φ z| ≤ 1 ∧ ∀ k ∈ Finset.range 4,
    ‖iteratedFDeriv ℝ k (fun w => φ w) z‖ ≤ 1

def scaledTest (U : Window) (φ : PlaneTest) (z : ℂ) (δ : ℝ) : Test U :=
  asTest U (fun w => φ ((w - z) / (δ : ℂ)))

/-- An almost-sure norm bound, uniform over tests and locations. Pointwise
almost-sure bounds for each deterministic test do not suffice. -/
def NegativeRegularity {U : Window} (h : Fld U) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ ε : ℚ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ φ : PlaneTest, NormalizedTest φ →
      ∀ z ∈ K, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        Metric.closedBall z δ ⊆ points U →
          |h (scaledTest U φ z δ)| ≤ C * Real.rpow δ (2 - (ε : ℝ))

def SmallCarpet (U : Window) (A : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points U →
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N,
      volume {z : ℂ | ∃ w ∈ A ∩ K, dist z w < (2 : ℝ) ^ (-(n : ℤ))} ≤
        ENNReal.ofReal (C * Real.rpow 2 (- (n : ℝ) * d))

def AgreeOff {U : Window} (A : Set ℂ) (h k : Fld U) : Prop :=
  ∀ φ : Test U, Disjoint (tsupport φ) A → h φ = k φ

def fullCarpet : ℕ → (U : Window) → ℝ → Fld U → Set ℂ
  | 0, U, _, _ => frontier (points U)
  | n + 1, U, c, h =>
    let A := twoValued U c (2 * heightGap) (2 * heightGap) h
    closure (A.trace ∪ ⋃ i : ℕ, ⋃ (_ : CellIndex U A i),
      fullCarpet n (cell U A i) (A.label i) (restrictField (cell U A i) h))

def ContentMeasure (a : Curve) (ν : Measure ℝ) : Prop :=
  ν (Icc 0 1)ᶜ = 0 ∧ ν {0} = 0 ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ν (Ioc s t) = ENNReal.ofReal (arcContent (a.part s t))

def contentMeasure (a : Curve) : Measure ℝ := Classical.epsilon (ContentMeasure a)

def orderedMarkMass (ν : Measure ℝ) : ℝ≥0∞ := ν.prod ν {p | p.1 < p.2}

example (U : Window) (c : ℝ) (h : Fld U) :
    fullCarpet 0 U c h = frontier (points U) := rfl
example (U : Window) : SmallCarpet U ∅ := by
  intro K hK hKU
  refine ⟨1, 1, by norm_num, by norm_num, 0, ?_⟩
  intro n hn
  simp

end CriticalFK.S10
