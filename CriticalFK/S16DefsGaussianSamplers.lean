import CriticalFK.S01DefsCylinder
import CriticalFK.S16DefsSamplers
import Mathlib.Probability.Distributions.Gaussian.Real

/-! S16's maximum, bridge/tail and likelihood samplers, pp.154–155.
They use S01's cylinder carrier, lateral law and three-dimensional Wiener law.
No existence, continuity or measure-class theorem is assumed in the data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- Canonical law of a BES(3) height tail from x below barrier b, variance one. -/
def tailHeight (b x : ℝ) (w : S01.VectorPath) (t : ℝ≥0) : ℝ :=
  b - Real.sqrt ((b - x + w 0 t)^2 + (w 1 t)^2 + (w 2 t)^2)

/-- Continuous-path version, with zero fallback for an invalid raw input. -/
def continuousHalfVersion (f : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  if h : Continuous f then ⟨f, h⟩ else ContinuousMap.const _ 0

def tailLaw (b x : ℝ) : Measure C(ℝ≥0, ℝ) :=
  S01.vectorWiener.map (fun w => continuousHalfVersion (tailHeight b x w))

def avoidsBarrier (b : ℝ) : Set C(ℝ≥0, ℝ) := {w | ∀ t, w t < b}

/-- Maximum height and location are independently randomized, before Palm weights. -/
def maximumSampler (height position : Measure ℝ) : Measure S01.CylinderField :=
  ((S01.shapeLaw.prod height).prod position).map fun s =>
    S01.translateCylinder s.2 (shift (S01.cylinderShape 0 s.1.1) s.1.2)

/-- Brownian bridge on [-m,m], unconditioned with respect to the upper barrier.
The bridge is allowed to exceed either endpoint and the tail barrier. -/
def bridgeMean (m x y : ℝ) (w : MoT.HalfPath) (t : ℝ) : ℝ :=
  let u := (t + m) / (2 * m)
  (1 - u) * x + u * y + w (t + m).toNNReal - u * w (2 * m).toNNReal

abbrev SlabNoise := MoT.HalfPath × S01.VectorPath × S01.VectorPath × PlaneField

def slabNoiseLaw : Measure SlabNoise :=
  MoT.wiener.prod (S01.vectorWiener.prod (S01.vectorWiener.prod S01.lateralLaw))

/-- Endpoints must be below K in the theorem, not in the raw data type. -/
def slabRadial (m K : ℝ) (xy : ℝ × ℝ) (w : SlabNoise) (t : ℝ) : ℝ :=
  if t < -m then tailHeight K xy.1 w.2.1 (-m - t).toNNReal
  else if m < t then tailHeight K xy.2 w.2.2.1 (t - m).toNNReal
  else bridgeMean m xy.1 xy.2 w.1 t

def slabField (m K : ℝ) (xy : ℝ × ℝ) (w : SlabNoise) : S01.CylinderField :=
  restrictField deletedPlane w.2.2.2 +
    regular deletedPlane (fun z => slabRadial m K xy w (Real.log ‖z‖))

def slabSampler (m K : ℝ) (endpoints : Measure (ℝ × ℝ)) : Measure S01.CylinderField :=
  (endpoints.prod slabNoiseLaw).map (fun s => slabField m K s.1 s.2)

/-- Log-GFF Dirichlet energy, normalized by 1/(2π). -/
def shiftEnergy (f : ℂ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z : ℂ,
    (fderiv ℝ f z 1)^2 + (fderiv ℝ f z Complex.I)^2

/-- Gaussian forward likelihood for a pairing of variance E. -/
def gaussianLikelihood (E L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (L - E / 2))

def smoothInteriorShift (U : Window) (f : ℂ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ points U

/-- Full field, not a field modulo its constant. -/
def addCylinder (f : ℂ → ℝ) (h : S01.CylinderField) : S01.CylinderField :=
  h + regular deletedPlane f

/-- Deterministic Hilbert-space shift: H₀¹ membership is specified by an actual
smooth approximation in the Dirichlet norm, and local L² convergence. -/
def DirichletShift (U : Window) (f : ℂ → ℝ) : Prop :=
  Measurable f ∧ MemLp f 2 volume ∧ Function.support f ⊆ points U ∧
  ∃ g : ℕ → ℂ → ℝ, (∀ n, smoothInteriorShift U (g n)) ∧
    Tendsto (fun n => ∫ z, |g n z - f z|^2) atTop (𝓝 0) ∧
    CauchySeq (fun n => (shiftEnergy (g n)) ) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      shiftEnergy (fun z => g n z - g k z) < ε)

def laplace (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 +
    fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z Complex.I

def dirichletPairing (f : ℂ → ℝ) (h : S01.CylinderField) : ℝ :=
  h (asTest deletedPlane (fun z => -(laplace f z) / (2 * Real.pi)))

def endpointSampler (K : ℝ) : Measure (ℝ × ℝ) :=
  let ν := samplingMeasure ((gaussianReal 0 1).restrict (Iio K))
  ν.prod ν

def bridgeMixture : Measure S01.CylinderField :=
  Measure.sum (fun n : ℕ => (2 : ℝ≥0∞)^(-(n+1 : ℕ) : ℤ) •
    slabSampler ((n : ℝ)+1) ((n : ℝ)+1) (endpointSampler ((n : ℝ)+1)))

def exteriorReader (U : Window) (h : S01.CylinderField) :
    Fld (win (points deletedPlane \ closure (points U))) :=
  restrictField (win (points deletedPlane \ closure (points U))) h

example : slabNoiseLaw univ = 1 := by unfold slabNoiseLaw; exact measure_univ
example : gaussianLikelihood 0 0 = 1 := by simp [gaussianLikelihood]
example (m x y : ℝ) (w : MoT.HalfPath) :
    bridgeMean m x y w (-m) = x + w 0 := by simp [bridgeMean]
example (f : ℂ → ℝ) (h : S01.CylinderField) :
    addCylinder f h = h + regular deletedPlane f := rfl

end CriticalFK.S16
