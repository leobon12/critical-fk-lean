import CriticalFK.S06DefsLocal
import CriticalFK.S04DefsEstimates

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06

/-- Intrinsic weighted distance; no minimizer is presumed. -/
def weightedDistance (U : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞)
    (x y : ℂ) : ℝ≥0∞ :=
  ⨅ (p : InteriorPath U) (_ : p.1 0 = x) (_ : p.1 1 = y), weightedLength D w p.1

/-- Four initial levels are absorbed in the coarse links. -/
def scale (n : ℕ) : ℝ := Real.exp (-((n : ℝ) + 4))
def mesh (n : ℕ) (x : ℝ) : ℝ := scale n * (⌊x / scale n⌋ : ℤ)
def boxCenter (n : ℕ) (x : ℝ) : ℂ := (x : ℂ) + (4 * scale n : ℝ) * Complex.I
def terminal (n : ℕ) (x : ℝ) : Set ℂ := Metric.closedBall (boxCenter n x) (scale n / 4)
def connectorBox (n : ℕ) (x : ℝ) : Set ℂ :=
  {z | |z.re - x| < 64 * scale n ∧ scale n / 8 < z.im ∧ z.im < 64 * scale n}

/-- Surrounding circuits and bridges to all possible immediate coarser mesh ancestors.
Using non-singleton terminals is crucial for all-order positive moments. -/
def nodeCost (D : ℂ → ℂ → ℝ≥0∞) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  windingCost D (boxCenter n x) (scale n) +
  ∑ j : Fin 3,
    let y := mesh (n - 1) (x + ((j : ℕ) - 1 : ℝ) * scale n)
    windingCost D (boxCenter (n - 1) y) (scale (n - 1)) +
      setCost D (connectorBox n x) (terminal n x) (terminal (n - 1) y)

def hub (x : ℝ) : ℂ := (x : ℂ) + Complex.I
def hubTerminal (x : ℝ) : Set ℂ := Metric.closedBall (hub x) (1 / 8)
def coarseBox : Set ℂ := {z | -2 < z.re ∧ z.re < 3 ∧ 0 < z.im ∧ z.im < 5 / 2}
def coarseCost (D : ℂ → ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  windingCost D (hub 0) (1 / 4) + windingCost D (hub 1) (1 / 4) +
  setCost D coarseBox (hubTerminal 0) (hubTerminal 1) +
  ∑ j ∈ Finset.Icc (-30 : ℤ) 30,
    let x := (j : ℝ) * scale 0
    windingCost D (boxCenter 0 x) (scale 0) +
      setCost D coarseBox (terminal 0 x) (hubTerminal 0)

/-- The mass interval is to the right of every point represented by this mesh cell. -/
def chargedMass (m : Measure ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  m (Ioo (x + 32 * scale n) (x + 33 * scale n))

def nodeRatio (γ θ : ℝ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ)
    (n : ℕ) (x : ℝ) : ℝ≥0∞ := nodeCost D n x / chargedMass m n x ^ alpha γ θ

/-- Countable finite-prefix supremum, not an uncountable path supremum. -/
def slabMajorant (γ θ : ℝ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ) : ℝ≥0∞ :=
  coarseCost D / m (Ioo 1 2) ^ alpha γ θ +
  ⨆ (x : ℚ) (_ : (x : ℝ) ∈ Icc (-1/2 : ℝ) (1/2)) (N : ℕ),
    ∑ n ∈ Finset.range N, nodeRatio γ θ D m (n + 1) (mesh (n + 1) x)

/-- Plane coordinates on a chosen strip side, oriented toward the chosen end. -/
def orient (k : ℤ) (upper right : Bool) (z : ℂ) : ℂ :=
  ((k : ℝ) + (if right then z.re else -z.re) : ℝ) +
    (if upper then Real.pi - z.im else z.im : ℝ) * Complex.I

def lateralProxy (γ : ℝ) (h : HField) (k : ℤ) (upper right : Bool) : ℂ → ℂ → ℝ≥0∞ :=
  let g := S03F1.comp quantumStrip Complex.exp h
  fun x y => weightedDistance (points quantumStrip) (localProxy quantumStrip g)
    (upperWeight γ) (orient k upper right x) (orient k upper right y)

def lateralBoundary (γ : ℝ) (h : HField) (k : ℤ) (upper right : Bool) : Measure ℝ :=
  let g := S03F1.comp quantumStrip Complex.exp h
  ((CriticalFK.S04.stripLengthInitial γ g).restrict
    {z | z.im = if upper then Real.pi else 0}).map
      (fun z => if right then z.re - k else k - z.re)

def lateralCoefficient (γ θ : ℝ) (h : HField) (k : ℤ) : ℝ≥0∞ :=
  ∑ upper : Bool, ∑ right : Bool,
    slabMajorant γ θ (lateralProxy γ h k upper right) (lateralBoundary γ h k upper right)

def radialOscillation (a C : ℝ) (w : TwoSided) (k : ℤ) : ℝ :=
  sSup ((fun t => |CriticalFK.S04.radialDeficit a w t -
    CriticalFK.S04.radialDeficit a w k|) '' Icc ((k : ℝ) - C) ((k : ℝ) + C))

def radialFactor (a d C R : ℝ) (w : TwoSided) (k : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-d * CriticalFK.S04.radialDeficit a w k +
    C * radialOscillation a R w k))

/-- One common random constant for both directions and sides, independent of perimeter s.
The inverse total boundary exponent is -(1-theta)*beta, not -beta. -/
def accessConstant (γ θ : ℝ) (ω : CriticalFK.S04.StripNoise) : ℝ≥0∞ :=
  100 * ENNReal.ofReal (CriticalFK.S04.boundaryScale γ ^ (-beta γ)) *
    CriticalFK.S04.shapePerimeter γ ω ^ (-(1 - θ) * beta γ) *
    ∑' k : ℤ, lateralCoefficient γ θ ω.2 k *
      radialFactor (CriticalFK.S04.drift γ) (deficit θ) 10 4 ω.1 k

/-- The parent proxy in the S04 bounded unit-disk chart. -/
def unitProxy (γ : ℝ) (h : CriticalFK.S04.StripField) : ℂ → ℂ → ℝ≥0∞ :=
  localProxy dWin (chg γ dWin (fun z => Complex.log (CriticalFK.S04.uncayley z)) h)

/-- Fixed reflected Neumann model of S04; only the metric costs are new S06 objects. -/
def modelProxy (γ : ℝ) (h : PlaneField) : ℂ → ℂ → ℝ≥0∞ :=
  weightedDistance (points hWin) (localProxy hWin (restrictField hWin h))
    (fun z => ENNReal.ofReal ((2 : ℝ) ^ (xi0 * (Q0 - 2)) *
      (min 1 z.im) ^ (-chargeWeight γ)))
def modelBoundary (γ : ℝ) (h : PlaneField) : Measure ℝ :=
  CriticalFK.S04.boundaryInitial γ univ (restrictField hWin h)
def modelRatio (γ θ : ℝ) (h : PlaneField) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  nodeRatio γ θ (modelProxy γ h) (modelBoundary γ h) n x

def X (h : PlaneField) (n : ℕ) (x : ℝ) : ℝ :=
  2 * ((n : ℝ) + 4) - CriticalFK.S04.semicircleAverage h ((n : ℝ) + 4) x
/-- Exact residual correction, including the nonnegative Qγ-2 term. -/
def residual (γ θ : ℝ) (h : PlaneField) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  modelRatio γ θ h n x * ENNReal.ofReal
    (Real.exp (deficit θ * (X h n x + (LQGMetric.Q γ - 2) * ((n : ℝ) + 4))))

def meshCenters (n : ℕ) : Set ℝ := {x | ∃ j : ℤ, x = (j : ℝ) * scale n ∧ x ∈ Icc (-1) 1}
def visitCount (h : PlaneField) (x y J : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, if X h (n + 1) x + y ∈ Icc 0 J then 1 else 0

example (n : ℕ) : 0 < scale n := Real.exp_pos _
example (γ θ : ℝ) (h : PlaneField) (n : ℕ) (x : ℝ) :
    residual γ θ h n x = modelRatio γ θ h n x * ENNReal.ofReal
      (Real.exp (deficit θ * (X h n x + (LQGMetric.Q γ - 2) * ((n : ℝ) + 4)))) := rfl
example (a d C R : ℝ) (w : TwoSided) (k : ℤ) : radialFactor a d C R w k ≠ 0 := by
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
end CriticalFK.S06
