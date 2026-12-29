import CriticalFK.S14DefsKernels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Field classes and the scalar normalization mechanism, pp. 136–137.
F is the existing owner's field space. `add` and `area` are its actual operations;
these definitions impose no measurability, existence or chaos-covariance theorem.
All law constructors return Measure, even off their valid parameter sets. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace CriticalFK.S14

def SameFieldClass {F : Type*} [MeasurableSpace F] (P Q : Measure F) : Prop :=
  P ≪ Q ∧ Q ≪ P

/-- Positive-density mixtures must be specified before comparing their null sets. -/
def arbitraryAreaLaw {F : Type*} [MeasurableSpace F] (shape : Measure F)
    (constant : Measure ℝ) (add : F → ℝ → F) : Measure F :=
  (shape.prod constant).map (fun p => add p.1 p.2)

/-- Total scalar area of a bounded perturbation, with critical exponent TWO. -/
def perturbationArea {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (g : Z → ℝ) (u : ℝ) : ℝ :=
  ∫ z, Real.exp (2 * u * g z) ∂μ

/-- Total normalization; positivity and finiteness are separate propositions. -/
def areaConstant (a : ℝ) : ℝ := if 0 < a then -(Real.log a) / 2 else 0

def oldConstant {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (g : Z → ℝ) (u : ℝ) : ℝ :=
  areaConstant (perturbationArea μ g u)

def unitAreaLaw {F : Type*} [MeasurableSpace F] (shape : Measure F)
    (area : F → ℝ) (add : F → ℝ → F) : Measure F :=
  shape.map (fun f => add f (areaConstant (area f)))

/-- Refresh u, KEEP the normalization from the old coefficient. -/
def refreshedField {B F : Type*} (base : B → F) (addDirection : F → ℝ → F)
    (addConstant : F → ℝ → F) (A : B → ℝ → ℝ)
    (b : B) (old fresh : ℝ) : F :=
  addConstant (addDirection (base b) fresh) (areaConstant (A b old))

/-- Constant changes: boundary length and elapsed Cauchy time use exp c;
area uses exp (2c). Passage-cost units are supplied separately. -/
def boundaryFactor (c : ℝ) : ℝ := Real.exp c
def areaFactor (c : ℝ) : ℝ := Real.exp (2 * c)

/-- A concrete definition of the local statement to which transfer applies:
an event on actual local fields and evaluated local profile laws. -/
def localAssertion {X L Y : Type*} (localData : X → L) (vector : X → Y)
    (event : Set (L × Y)) : Set X :=
  (fun x => (localData x, vector x)) ⁻¹' event

theorem areaConstant_one : areaConstant 1 = 0 := by simp [areaConstant]
theorem boundaryFactor_zero : boundaryFactor 0 = 1 := by simp [boundaryFactor]
theorem areaFactor_zero : areaFactor 0 = 1 := by simp [areaFactor]
theorem perturbationArea_zero {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    perturbationArea μ (fun _ => 0) 0 = 1 := by
  simp [perturbationArea]
theorem refreshedField_keeps_constant {B F : Type*} (base : B → F)
    (d : F → ℝ → F) (a : F → ℝ → F) (A : B → ℝ → ℝ) (b : B) (u v : ℝ) :
    refreshedField base d a A b u v = a (d (base b) v) (areaConstant (A b u)) := rfl

end CriticalFK.S14
