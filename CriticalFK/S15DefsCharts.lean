import CriticalFK.S15DefsRealizations

/-! Local chart domains are retained explicitly. A continuous extension of a
planar chart over the whole sphere can have extra preimages of a ring. Merely
restricting the list of allowed target rings does not remove those preimages. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

structure ChartReadouts (Ω X : Type*) [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] extends RawReadouts Ω X where
  chartDomain : ℕ → Ω → Set X

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]

local instance roundChartMetric : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- Preferred concrete adapter for sphere data. The entire through path stays
in the actual chart, including its boundary ports. The spherical-advance family
continues to contain ALL paths on the sphere carrier. -/
def geometricChartReadouts (P : Measure Ω) (A : ℕ → Ω → Measure X)
    (plane : ℕ → Ω → C(X, ℂ)) (sphere : ℕ → Ω → C(X, ST2.Sphere))
    (perimeter : ℕ → ℝ) (domain : ℕ → Ω → Set X)
    (allowed : RoundRing → Prop) (tests : Set ℂ → Prop) : ChartReadouts Ω X where
  toRawReadouts :=
    { geometricRawReadouts P A plane sphere perimeter allowed tests with
      ringFamily := fun j ω R =>
        {γ | Set.range γ ⊆ domain j ω ∧ (plane j ω).comp γ ∈ R.through} }
  chartDomain := domain

/-- Chart-local density budget with zero extension, finite partition caps and
the fixed-N-before-discrete-index order. No Jacobian estimate for the comparison
map is assumed. Constants are the same for every ordinary test in U8.5-raw_on. -/
def DensityBudgetOn (A : ℕ → Measure X) (ψ : ℕ → C(X, ℂ))
    (domain : ℕ → Set X) (unit : ℕ → ℝ) (U : Set ℂ) (c C a : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ g : ℕ → X → ℝ≥0∞,
    ∀ᶠ j in atTop,
      Measurable (g j) ∧ (∀ x ∉ domain j, g j x = 0) ∧
      ENNReal.ofReal (unit j) * energy (A j) (g j) ≤
        ENNReal.ofReal C * volume (enlargement U (C * Real.exp (-a*N))) ∧
      ∀ γ : Curve X, Set.range γ ⊆ domain j → Set.range (ψ j ∘ γ) ⊆ U →
        ENNReal.ofReal (c * projectedDiameter (ψ j) γ - C * Real.exp (-a*N)) ≤
          lineIntegral (g j) γ ∧
        ∀ (n : ℕ) (t : Fin (n+1) → Time), StrictMono t →
          ENNReal.ofReal (c * partitionAdvance ((ψ j).comp γ) n t -
            C * Real.exp (-a*N) * n) ≤ lineIntegral (g j) γ

example (P : Measure Ω) (A : ℕ → Ω → Measure X)
    (plane : ℕ → Ω → C(X, ℂ)) (sphere : ℕ → Ω → C(X, ST2.Sphere))
    (p : ℕ → ℝ) (allowed : RoundRing → Prop) (tests : Set ℂ → Prop)
    (j : ℕ) (ω : Ω) (R : RoundRing) :
    (geometricChartReadouts P A plane sphere p (fun _ _ => univ) allowed tests).ringFamily j ω R =
      (geometricRawReadouts P A plane sphere p allowed tests).ringFamily j ω R := by
  ext γ
  simp [geometricChartReadouts, geometricRawReadouts]

end CriticalFK.S15
