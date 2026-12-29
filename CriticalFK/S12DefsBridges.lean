import CriticalFK.S12DefsPrimary
import CriticalFK.S12DefsMosaics
import CriticalFK.S08DefsLaws
import CriticalFK.S03DefsDisks
import Mathlib.Probability.Distributions.Geometric

/-! Endpoint and bridge readouts of the owner's raw E5.1 walk, p.113.
The two coordinates are not independent at a discrete step. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical
namespace CriticalFK.S12

abbrev IntegerEndpoint := ℤ × ℤ

def integerEndpoint {n : ℕ} (w : Fin n → S08.RawMove) : IntegerEndpoint :=
  ∑ i, match (w i).1 with
    | .left => ((w i).2, 0)
    | .right => (0, (w i).2)

def endpointLaw (n : ℕ) : Measure IntegerEndpoint :=
  (S08.rawWordLaw S03.cStar S03.f S03.gTilde n).map integerEndpoint

def scaledEndpoint (P : ℝ) (z : IntegerEndpoint) : ℝ × ℝ := (z.1 / P, z.2 / P)

def cauchyPairDensity (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  F05.cauchyDensity (Real.pi * t / 2) z.1 *
    F05.cauchyDensity (Real.pi * t / 2) z.2

def stepCount (P t : ℝ) : ℕ := ⌊F05.peelingTime P * t⌋₊

/-- Parameter u is in [0,1]; the path is constant after its endpoint. -/
def unitWordPath {n : ℕ} (P : ℝ) (w : Fin n → S08.RawMove) : SidePath :=
  GMCTilings.stepPath (Real.toNNReal (1 / (n : ℝ)))
    (fun j => WithLp.toLp 2 ![(S08.wordVector w j).1 / P,
      (S08.wordVector w j).2 / P])

def endpointBridge (P t : ℝ) (z : IntegerEndpoint) : Measure SidePath :=
  (normalizeRestriction (S08.rawWordLaw S03.cStar S03.f S03.gTilde (stepCount P t))
    {w | integerEndpoint w = z}).map (unitWordPath P)

/-- Density-kernel definition of the canonical bridge, including BOTH pinned
ends and all finite-dimensional laws. Never conditions on a singleton of zero mass. -/
def IsPairBridge (ν : Measure SidePath) (t : ℝ) (z : ℝ × ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
  (∀ᵐ w ∂ν, S08.vectorEval w 0 = 0 ∧
    ∀ u : ℝ≥0, 1 ≤ u → S08.vectorEval w u = z) ∧
  ∀ (r : ℕ) (τ : Fin (r + 1) → ℝ≥0), StrictMono τ →
    0 < τ 0 → τ (Fin.last r) < 1 →
    ∀ f : (Fin (r + 1) → ℝ × ℝ) → ℝ,
      Continuous f → Bornology.IsBounded (range f) →
      (∫ w, f (fun i => S08.vectorEval w (τ i)) ∂ν) =
      ∫ y : Fin (r + 1) → ℝ × ℝ, f y *
        (cauchyPairDensity (t * τ 0) (y 0) *
          (∏ i : Fin r, cauchyPairDensity (t * ((τ i.succ : ℝ) - τ i.castSucc))
            (y i.succ - y i.castSucc)) *
          cauchyPairDensity (t * (1 - τ (Fin.last r))) (z - y (Fin.last r)) /
          cauchyPairDensity t z)

def pairBridge (t : ℝ) (z : ℝ × ℝ) : Measure SidePath :=
  if h : ∃ ν, IsPairBridge ν t z then h.choose else 0

def UniformEndpointLLT : Prop :=
  ∀ a A : ℝ, 0 < a → a < A → ∀ K : Set (ℝ × ℝ), IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
      ∀ t ∈ Icc a A, ∀ z : IntegerEndpoint, scaledEndpoint P z ∈ K →
      |P ^ 2 * (endpointLaw (stepCount P t) {z}).toReal -
        cauchyPairDensity t (scaledEndpoint P z)| < ε

def FluidEndpointPositive : Prop :=
  ∀ a A : ℝ, 0 < a → a < A → ∀ K : Set (ℝ × ℝ), IsCompact K →
    ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ t ∈ Icc a A,
      ∀ z : IntegerEndpoint, scaledEndpoint P z ∈ K →
        0 < endpointLaw (stepCount P t) {z}

def BridgeConvergence : Prop :=
  ∀ (P t : ℕ → ℝ) (z : ℕ → IntegerEndpoint) (T : ℝ) (Z : ℝ × ℝ),
    (∀ n, 1 < P n) → Tendsto P atTop atTop → 0 < T →
    Tendsto t atTop (𝓝 T) →
    Tendsto (fun n => scaledEndpoint (P n) (z n)) atTop (𝓝 Z) →
    WeakLimit (fun n => endpointBridge (P n) (t n) (z n)) (pairBridge T Z)

/-- Geometric runs are supplied by S08; no new ring law is introduced. -/
def runTotal (runs : List ℕ) : ℕ := runs.sum

example : integerEndpoint (fun i : Fin 0 => Fin.elim0 i) = 0 := by
  simp [integerEndpoint]
example : cauchyPairDensity 0 (0, 0) = 0 := by
  simp [cauchyPairDensity, F05.cauchyDensity]
example (t : ℝ) (z : ℝ × ℝ) (h : ¬ ∃ ν, IsPairBridge ν t z) :
    pairBridge t z = 0 := by simp [pairBridge, h]
example : runTotal [0, 2, 1] = 3 := rfl

end CriticalFK.S12
