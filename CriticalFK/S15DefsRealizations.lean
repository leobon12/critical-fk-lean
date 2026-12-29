import CriticalFK.S15DefsBudgets
import CriticalFK.S15DefsGerms
import CriticalFK.S12DefsVariational

/-! Concrete adapters from owner-supplied geometric data. In applications use
these constructors, rather than arbitrary numeric cost fields in the raw records.
No existence, convergence, measurability or probability assertion is assumed. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Every candidate cost is the actual annular EL, with the same unnormalized
area as the variational observations. The selection/fallback is unchanged. -/
def measuredPrototype (P : Measure Ω) (w : Ω → ℝ≥0∞)
    (A : ℕ → Ω → Measure X) (annulus : ℕ → Ω → ℕ → JordanRing X)
    (accept : ℕ → Ω → ℕ → Prop) : Prototype Ω :=
  ⟨P, w, accept, fun j ω k => extremalLength (A j ω) (annulus j ω k).through⟩

/-- Both owner-defined profile envelopes are retained in one countable vector. -/
def variationalGermData (P : Measure Ω)
    (fields : Ω → PlaneField × S10.AuxiliaryField)
    (a : Ω → S12.VariationalArray (fun _ : ℕ => X))
    (support : ℕ → Set ℂ) (rotate : ℂ → ℝ → Ω → Ω) : GermData Ω where
  law := P
  fields := fields
  profile := fun ω q => if q % 2 = 0 then (a ω).lowerProfile (q/2)
    else (a ω).upperProfile (q/2)
  support := fun q => support (q/2)
  rotate := rotate

/-- Positive finite-radius directional costs are read in the chosen EL units.
This exact variational family, with STRICT tubes, can be sandwiched by S12's
countable buffers. Measurability/locality of that sandwich is a statement goal. -/
def normalizedDirectionalCost (A : ℕ → Measure X) (ψ : ℕ → C(X, ℂ))
    (b : ℕ → ℝ) (x : ℂ) (θ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  Filter.limsup (fun j =>
    extremalLength (A j) {γ | (ψ j).comp γ ∈ directionalFamily x θ ((2 : ℝ)^(-(k : ℤ)))} /
      ENNReal.ofReal (b j)) atTop

local instance roundReadoutMetric : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- Actual all-curve families, not caller-provided lower-bound surrogates.
The planar map may be a continuous extension of a buffered chart; its allowed
ring predicate restricts to the region where it agrees with that chart. -/
def geometricRawReadouts (P : Measure Ω) (A : ℕ → Ω → Measure X)
    (plane : ℕ → Ω → C(X, ℂ)) (sphere : ℕ → Ω → C(X, ST2.Sphere))
    (perimeter : ℕ → ℝ) (allowed : RoundRing → Prop) (tests : Set ℂ → Prop) :
    RawReadouts Ω X where
  law := P
  area := A
  project := plane
  perimeter := perimeter
  allowedRing := allowed
  ringFamily := fun j ω R => {γ | (plane j ω).comp γ ∈ R.through}
  sphericalAdvance := fun j ω δ => advanceFamily (sphere j ω) δ
  ordinaryTest := tests

example (P : Measure Ω) (w : Ω → ℝ≥0∞) (A : ℕ → Ω → Measure X)
    (annulus : ℕ → Ω → ℕ → JordanRing X) (ok : ℕ → Ω → ℕ → Prop) (j ω k) :
    (measuredPrototype P w A annulus ok).annulusEL j ω k =
      extremalLength (A j ω) (annulus j ω k).through := rfl

example (P : Measure Ω) (fields : Ω → PlaneField × S10.AuxiliaryField)
    (a : Ω → S12.VariationalArray (fun _ : ℕ => X)) (support : ℕ → Set ℂ)
    (r : ℂ → ℝ → Ω → Ω) (ω : Ω) :
    (variationalGermData P fields a support r).profile ω 0 = (a ω).lowerProfile 0 := by
  simp [variationalGermData]
end CriticalFK.S15
