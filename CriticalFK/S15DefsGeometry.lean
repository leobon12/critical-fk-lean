import CriticalFK.S15DefsShells
import Mathlib.Topology.Homotopy.Basic

/-! Geometric tests for extremal length, p.138. These are parametrized Jordan
sets, not conformal parametrizations. Injectivity is tested separately. -/
noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal Classical
namespace CriticalFK.S15

abbrev Square := Time × Time
abbrev ClosedRing := {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

structure Quadrilateral (X : Type*) [TopologicalSpace X] where
  map : C(Square, X)

def Quadrilateral.Jordan (q : Quadrilateral X) : Prop := Function.Injective q.map

def Quadrilateral.domain (q : Quadrilateral X) : Set X :=
  q.map '' {p | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}

def Quadrilateral.side (q : Quadrilateral X) (axis upper : Bool) : Set X :=
  q.map '' {p | (if axis then (p.1 : ℝ) else (p.2 : ℝ)) = if upper then 1 else 0}

def Quadrilateral.crossings (q : Quadrilateral X) (axis : Bool) : Set (Curve X) :=
  crossingFamily q.domain (q.side axis false) (q.side axis true)

structure JordanRing (X : Type*) [TopologicalSpace X] where
  map : C(ClosedRing, X)

instance jordanRingMeasurable (X : Type*) [TopologicalSpace X] : MeasurableSpace (JordanRing X) :=
  MeasurableSpace.comap JordanRing.map (borel C(ClosedRing, X))

def JordanRing.Jordan (a : JordanRing X) : Prop := Function.Injective a.map

def JordanRing.domain (a : JordanRing X) : Set X :=
  a.map '' {z | 1 < ‖z.val‖ ∧ ‖z.val‖ < 2}

def JordanRing.boundary (a : JordanRing X) (outer : Bool) : Set X :=
  a.map '' {z | ‖z.val‖ = if outer then 2 else 1}

def JordanRing.through (a : JordanRing X) : Set (Curve X) :=
  crossingFamily a.domain (a.boundary false) (a.boundary true)

/-- Null homotopy keeps all intermediate loops in the open ring. -/
def ContractibleIn (U : Set X) (γ : Curve X) : Prop :=
  ∃ H : C(Time × Time, X),
    (∀ t, H (⟨0, by norm_num⟩, t) = γ t) ∧
    (∃ x, ∀ t, H (⟨1, by norm_num⟩, t) = x) ∧
    (∀ s, H (s, ⟨0, by norm_num⟩) = H (s, ⟨1, by norm_num⟩)) ∧
    ∀ p, H p ∈ U

def JordanRing.essential (a : JordanRing X) : Set (Curve X) :=
  {γ | γ ⟨0, by norm_num⟩ = γ ⟨1, by norm_num⟩ ∧
    (∀ t, γ t ∈ a.domain) ∧ ¬ ContractibleIn a.domain γ}

/-- Buffered round rings use fixed dimensionless strict margins. -/
structure RoundRing where
  center : ℂ
  radius : ℝ
  innerRatio : ℝ
  outerRatio : ℝ

def RoundRing.Valid (r : RoundRing) : Prop :=
  0 < r.radius ∧ 0 < r.innerRatio ∧ r.innerRatio < r.outerRatio

def RoundRing.domain (r : RoundRing) : Set ℂ :=
  {z | r.innerRatio * r.radius < dist z r.center ∧
    dist z r.center < r.outerRatio * r.radius}

def RoundRing.through (r : RoundRing) : Set (Curve ℂ) :=
  crossingFamily r.domain
    {z | dist z r.center = r.innerRatio * r.radius}
    {z | dist z r.center = r.outerRatio * r.radius}

/-- Projected, buffered directional passages; reversal is allowed. -/
def directionalFamily (x : ℂ) (θ s : ℝ) : Set (Curve ℂ) :=
  let coord := fun z : ℂ => Complex.exp (-θ * Complex.I) * (z - x)
  {γ | (∀ t, |(coord (γ t)).im| < s / 4 ∧ |(coord (γ t)).re| < 3 * s) ∧
    ((coord (γ ⟨0, by norm_num⟩)).re < -s ∧ s < (coord (γ ⟨1, by norm_num⟩)).re ∨
     (coord (γ ⟨1, by norm_num⟩)).re < -s ∧ s < (coord (γ ⟨0, by norm_num⟩)).re)}

/-- The germ depends only on countably many dyadic scales and buffered cost
coordinates. A finite constant may depend on the radius. -/
def DirectionalGerm (cost : ℂ → ℝ → ℕ → ℝ≥0∞) (x : ℂ) (θ : ℝ) : Prop :=
  ∃ k₀, ∀ k ≥ k₀, cost x θ k < ∞

example (x : X) : ¬ (Quadrilateral.mk (ContinuousMap.const Square x)).Jordan := by
  intro h
  have e := h (a₁ := (⟨0, by norm_num⟩, ⟨0, by norm_num⟩))
    (a₂ := (⟨1, by norm_num⟩, ⟨0, by norm_num⟩)) rfl
  have : (0 : ℝ) = 1 := congrArg (fun p : Square => (p.1 : ℝ)) e
  norm_num at this
example : (RoundRing.mk 0 1 1 2).Valid := by norm_num [RoundRing.Valid]
example (x : ℂ) (θ : ℝ) : DirectionalGerm (fun _ _ _ => 1) x θ := by
  exact ⟨0, fun _ _ => by norm_num⟩
end CriticalFK.S15
