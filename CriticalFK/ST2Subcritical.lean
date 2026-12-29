import CriticalFK.ST2Coordinates

/-! DMS Definition 4.21(ii): the ordinary weight is 4 − γ², not 2 or γ².
MoT.sphereAt is the area-biased disintegration of MoT.sphereField. Its old two marks
are discarded: only the three newly sampled marks enter the normalization below. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST2

def Subcritical (γ : ℝ) : Prop := Real.sqrt 2 < γ ∧ γ < 2
def QGamma (γ : ℝ) : ℝ := 2 / γ + γ / 2
def cGamma (γ : ℝ) : ℝ := (1 / γ) * Real.log (2 * (2 - γ))

def ordinarySphere (γ : ℝ) : Measure PlaneField := MoT.sphereAt γ (4 - γ ^ 2) 1
def originalArea (γ : ℝ) (h : PlaneField) : Measure Sphere :=
  (MoT.planeArea γ h).map pt

abbrev SubcriticalSample := PlaneField × (Fin 3 → Sphere)

def subcriticalSamples (γ : ℝ) : Measure SubcriticalSample :=
  (ordinarySphere γ).bind fun h =>
    (threeAreaMarks (originalArea γ h)).map (fun p => (h, p))

/-- The field after the three fresh area points are sent, in order, to 0, 1, ∞. -/
def hGamma (γ : ℝ) (s : SubcriticalSample) : PlaneField :=
  localField (QGamma γ)
    (recoordinate (QGamma γ) (scalarize (QGamma γ) s.1) (normalizingMap s.2))

def shiftedField (γ : ℝ) (s : SubcriticalSample) : PlaneField :=
  shift (hGamma γ s) (cGamma γ)

/-- The first expression in (1.4); its equality to μ^γ_{h^γ} is asserted below. -/
def nuGamma (γ : ℝ) (s : SubcriticalSample) : Measure Sphere :=
  (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • originalArea γ (shiftedField γ s)

/-- H^γ = ĥ^γ − (Qγ/2) log g as a scalar round-sphere distribution. -/
def HGamma (γ : ℝ) (s : SubcriticalSample) : HMinusOne :=
  scalarize (QGamma γ) (shiftedField γ s)

def subcriticalState (γ : ℝ) (s : SubcriticalSample) : State :=
  (HGamma γ s, probabilityVersion (nuGamma γ s))

def subcriticalLaw (γ : ℝ) : Law :=
  probabilityVersion ((subcriticalSamples γ).map (subcriticalState γ))

/-- The circle-average convention used before (1.3). -/
def subcriticalDensity (γ : ℝ) (h : PlaneField) (ε : ℝ) (z : ℂ) : ℝ :=
  ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg h ε z)

def AvoidsMarks (φ : C(ℂ, ℝ)) : Prop :=
  HasCompactSupport φ ∧ Disjoint (tsupport φ) ({0, 1} : Set ℂ)

def CircleAreaConvention (γ : ℝ) : Prop :=
  ∀ φ : C(ℂ, ℝ), AvoidsMarks φ →
    TendstoInMeasure (subcriticalSamples γ)
      (fun ε s => ∫ z : ℂ, φ z * subcriticalDensity γ (hGamma γ s) ε z)
      (𝓝[>] (0 : ℝ)) (fun s => ∫ z : ℂ, φ z ∂MoT.planeArea γ (hGamma γ s))

/-- These assertions rule out every off-domain fallback in the definitions of the law. -/
structure SubcriticalSetup (γ : ℝ) : Prop where
  raw_probability : IsProbabilityMeasure (ordinarySphere γ)
  raw_area_one : ∀ᵐ h ∂ordinarySphere γ, originalArea γ h univ = 1
  raw_no_atoms : ∀ᵐ h ∂ordinarySphere γ, ∀ x, originalArea γ h {x} = 0
  raw_regular : ∀ᵐ h ∂ordinarySphere γ, ∃ H : HMinusOne, localField (QGamma γ) H = h
  mark_kernel_measurable : Measurable (fun h =>
    (threeAreaMarks (originalArea γ h)).map (fun p => (h, p)))
  sampling_probability : IsProbabilityMeasure (subcriticalSamples γ)
  fresh_marks_distinct : ∀ᵐ s ∂subcriticalSamples γ, DistinctMarks s.2
  coordinate : ∀ᵐ s ∂subcriticalSamples γ,
    FieldTransform (QGamma γ) (normalizingMap s.2) (hGamma γ s) s.1
  shifted_regular : ∀ᵐ s ∂subcriticalSamples γ,
    localField (QGamma γ) (HGamma γ s) = shiftedField γ s
  measure_identity : ∀ᵐ s ∂subcriticalSamples γ,
    nuGamma γ s = originalArea γ (hGamma γ s) ∧
    nuGamma γ s = (originalArea γ s.1).map (normalizingMap s.2).symm
  area_probability : ∀ᵐ s ∂subcriticalSamples γ, IsProbabilityMeasure (nuGamma γ s)
  state_measurable : AEMeasurable (subcriticalState γ) (subcriticalSamples γ)
  exact_area : ∀ᵐ s ∂subcriticalSamples γ,
    ((subcriticalState γ s).2 : Measure Sphere) = nuGamma γ s
  exact_law : (subcriticalLaw γ : Measure State) =
    (subcriticalSamples γ).map (subcriticalState γ)
  circle_convention : CircleAreaConvention γ

end CriticalFK.ST2
