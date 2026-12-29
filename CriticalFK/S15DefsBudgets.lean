import CriticalFK.S15DefsBackground
import CriticalFK.S15DefsPrototype
import CriticalFK.S09DefsComparison
import Mathlib.MeasureTheory.Measure.Prokhorov

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Sum by labels in estimates, but the total density is this finite sum. -/
def chargeDensity {m : ℕ} (N : ℕ) (f : Fin m → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ s, f s x

/-- Open Euclidean enlargement with an explicit strict buffer. -/
def enlargement (U : Set ℂ) (δ : ℝ) : Set ℂ := ⋃ z ∈ U, Metric.ball z δ

def projectedDiameter (ψ : X → ℂ) (γ : Curve X) : ℝ := Metric.diam (Set.range (ψ ∘ γ))

/-- Raw density/advance budget for one fixed planar test, with arbitrary finite
ordered subintervals retained before N tends to infinity. No uniform N-cutoff. -/
def DensityBudget (A : ℕ → Measure X) (ψ : ℕ → C(X, ℂ)) (unit : ℕ → ℝ)
    (U : Set ℂ) (c C a : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ g : ℕ → X → ℝ≥0∞,
    ∀ᶠ j in atTop,
      Measurable (g j) ∧
      ENNReal.ofReal (unit j) * energy (A j) (g j) ≤
        ENNReal.ofReal C * volume (enlargement U (C * Real.exp (-a * N))) ∧
      (∀ γ : Curve X, Set.range (ψ j ∘ γ) ⊆ U →
        ENNReal.ofReal (c * projectedDiameter (ψ j) γ - C * Real.exp (-a * N)) ≤
          lineIntegral (g j) γ)

/-- Finite ordered partitions record traversal multiplicity, not trace length. -/
def partitionAdvance (γ : Curve ℂ) (n : ℕ) (t : Fin (n+1) → Time) : ℝ :=
  ∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ))

def exitCount (γ : Curve ℂ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n+1) → Time) (_ : StrictMono t)
    (_ : ∀ i : Fin n, s ≤ dist (γ (t i.castSucc)) (γ (t i.succ))), (n : ℝ≥0∞)

/-- Clock changes are homeomorphisms of the closed unit interval. The measurable
selection theorem is separate; strict monotonicity preserves endpoints. -/
def IncreasingClock (f : Time ≃ₜ Time) : Prop := StrictMono f

/-- Closed positive advance and confinement, preserved in a uniform weak limit. -/
def FlowIn (Q : Measure (Curve ℂ)) (K : Set ℂ) (δ : ℝ) : Prop :=
  IsProbabilityMeasure Q ∧ Q {γ | Set.range γ ⊆ K ∧
    δ ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)} = 1

/-- Actual readouts used by the last part. X is the owner's surface carrier;
A is unnormalized conformal area, ψ the comparison homeomorphism. No budget
or EL lower bound is stored in this record. -/
structure RawReadouts (Ω X : Type*) [MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] where
  law : Measure Ω
  area : ℕ → Ω → Measure X
  project : ℕ → Ω → C(X, ℂ)
  perimeter : ℕ → ℝ
  allowedRing : RoundRing → Prop
  ringFamily : ℕ → Ω → RoundRing → Set (Curve X)
  sphericalAdvance : ℕ → Ω → ℝ → Set (Curve X)
  ordinaryTest : Set ℂ → Prop

example {m : ℕ} (N : ℕ) : chargeDensity N (fun _ : Fin m => fun _ : X => 0) = 0 := by
  funext x; simp [chargeDensity]
example (γ : Curve ℂ) (t : Fin 1 → Time) : partitionAdvance γ 0 t = 0 := by
  simp [partitionAdvance]
example : IncreasingClock (Homeomorph.refl Time) := fun _ _ h => h
example : enlargement (∅ : Set ℂ) 1 = ∅ := by simp [enlargement]
end CriticalFK.S15
