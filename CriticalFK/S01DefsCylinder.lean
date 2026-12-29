import CriticalFK.S01DefsLocal

/-! S01, pp.14–17. The exponential coordinate identifies the cylinder with ℂ \ {0}.
`CylinderField` is its scalar distribution in that coordinate, BEFORE charge correction.
Its flat local charts are `comp V exp`; measures below are on ℂ, with zero mass at 0.
The two-point compactification is ST2.Sphere, via `pt`, with ends `pt 0` and `pole`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

abbrev CylinderField := Fld deletedPlane
abbrev VectorPath := Fin 3 → MoT.HalfPath
abbrev ShapeSample := VectorPath × VectorPath × PlaneField

/-- A deterministic witness of the sample type, without any Brownian-law assertion. -/
def zeroShapeSample : ShapeSample := (0, 0, 0)

def vectorWiener : Measure VectorPath := Measure.pi (fun _ => MoT.wiener)
def lateralLaw : Measure PlaneField := MoT.gaussField ⊤ MoT.latC
def shapeLaw : Measure ShapeSample := vectorWiener.prod (vectorWiener.prod lateralLaw)

instance : IsProbabilityMeasure vectorWiener := by unfold vectorWiener; infer_instance
instance : IsProbabilityMeasure lateralLaw := by unfold lateralLaw; infer_instance
instance : IsProbabilityMeasure shapeLaw := by unfold shapeLaw; infer_instance

def drift (γ : ℝ) : ℝ := 2 / γ - γ / 2
def tiltPower (γ : ℝ) : ℝ := 2 * drift γ / γ

/-- Exactly the norm of a three-dimensional Brownian motion with vector drift. -/
def radialDeficit (a : ℝ) (ω : ShapeSample) (t : ℝ) : ℝ :=
  if 0 ≤ t then MoT.condPos 1 a ω.1 t.toNNReal
  else MoT.condPos 1 a ω.2.1 (-t).toNNReal

def lateralField (ω : ShapeSample) : CylinderField := restrictField deletedPlane ω.2.2
def cylinderShape (a : ℝ) (ω : ShapeSample) : CylinderField :=
  lateralField ω - regular deletedPlane (fun z => radialDeficit a ω (Real.log ‖z‖))

def chargedCylinder (q : ℝ) (h : CylinderField) : CylinderField :=
  h - regular deletedPlane (fun z => q * Real.log ‖z‖)

def cylinderChart (V : Window) (h : CylinderField) : Fld V :=
  MoT.S03F1.comp V Complex.exp h

def cylinderChaos (γ : ℝ) (h : CylinderField) : Measure ℂ :=
  normalizedChaos γ (chargedCylinder (ST2.QGamma γ) h)

def lateralCritical (ω : ShapeSample) : Measure ℂ :=
  criticalChaos (chargedCylinder 2 (lateralField ω))

def shapeMeasure (γ : ℝ) (a : ℝ) (ω : ShapeSample) : Measure ℂ :=
  cylinderChaos γ (cylinderShape a ω)

def L_gamma (γ : ℝ) (ω : ShapeSample) : ℝ≥0∞ := shapeMeasure γ (drift γ) ω univ

def criticalCylinderMeasure (ω : ShapeSample) : Measure ℂ :=
  (lateralCritical ω).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖))))

def criticalTotal (ω : ShapeSample) : ℝ≥0∞ := criticalCylinderMeasure ω univ
def normalizedCylinderArea (ω : ShapeSample) : Measure ℂ :=
  (criticalTotal ω)⁻¹ • criticalCylinderMeasure ω

def cylinderField (γ : ℝ) (ω : ShapeSample) : CylinderField :=
  shift (cylinderShape (drift γ) ω) (-Real.log (L_gamma γ ω).toReal / γ)
def criticalCylinderField (ω : ShapeSample) : CylinderField :=
  shift (cylinderShape 0 ω) (-Real.log (criticalTotal ω).toReal / 2)

def tiltWeight (γ : ℝ) (ω : ShapeSample) : ℝ≥0∞ := (L_gamma γ ω) ^ tiltPower γ
def tiltNormalizer (γ : ℝ) : ℝ≥0∞ := ∫⁻ ω, tiltWeight γ ω ∂shapeLaw
def tiltDensity (γ : ℝ) (ω : ShapeSample) : ℝ≥0∞ :=
  tiltWeight γ ω / tiltNormalizer γ
def tiltedShapeLaw (γ : ℝ) : Measure ShapeSample := shapeLaw.withDensity (tiltDensity γ)

def cylinderSlab (u v : ℝ) : Set ℂ := {z | z ≠ 0 ∧ Real.log ‖z‖ ∈ Icc u v}
def cylinderTail (K : ℝ) : Set ℂ := {z | z ≠ 0 ∧ K < |Real.log ‖z‖|}
def slabWindow (u v : ℝ) : Window := win {z | z ≠ 0 ∧ Real.log ‖z‖ ∈ Ioo u v}

/-- The round scalar adds +q log cosh(t), with no extra constant. -/
def RoundCylinderRep (q : ℝ) (h : CylinderField) (H : ST2.HMinusOne) : Prop :=
  restrictField deletedPlane (ST2.scalarPlane H) =
    h + regular deletedPlane (fun z => q * Real.log (Real.cosh (Real.log ‖z‖)))
def roundCylinderScalar (q : ℝ) (h : CylinderField) : ST2.HMinusOne :=
  Classical.epsilon (RoundCylinderRep q h)

def criticalCylinderState (ω : ShapeSample) : ST2.State :=
  (roundCylinderScalar 2 (criticalCylinderField ω),
    ST2.probabilityVersion ((normalizedCylinderArea ω).map pt))

/-- Append a third area sample; the first and third marks are the two cylinder ends. -/
def endSampleLaw : Measure (ShapeSample × ST2.Sphere) :=
  shapeLaw.bind (fun ω => ((normalizedCylinderArea ω).map pt).map (fun z => (ω, z)))
def endMarkedState (x : ShapeSample × ST2.Sphere) : ST2.State :=
  ST2.resampledState (criticalCylinderState x.1) ![pt 0, x.2, pole]
/-- The critical field on the cylinder with THREE fresh, conditionally independent area samples; the two ends are
not marks. This is the limit of `ST2.subcriticalLaw` (three fresh area marks) without DMS Proposition A.13. The law with the two ends as marks is `P2_6_ends`. -/
def tripleSampleLaw : Measure (ShapeSample × (Fin 3 → ST2.Sphere)) :=
  shapeLaw.bind (fun ω =>
    (ST2.threeAreaMarks ((normalizedCylinderArea ω).map pt)).map (fun p => (ω, p)))
def tripleMarkedState (x : ShapeSample × (Fin 3 → ST2.Sphere)) : ST2.State :=
  ST2.resampledState (criticalCylinderState x.1) x.2
def cylinderLimitLaw : Measure ST2.State := tripleSampleLaw.map tripleMarkedState

/-- Flat horizontal translation by s is z ↦ exp(s)z. The field uses the inverse map. -/
def translateCylinder (s : ℝ) (h : CylinderField) : CylinderField :=
  MoT.S03F1.comp deletedPlane (fun z => (Real.exp (-s) : ℂ) * z) h
def translateArea (s : ℝ) (μ : Measure ℂ) : Measure ℂ :=
  μ.map (fun z => (Real.exp s : ℂ) * z)

def SmoothTranslationDensity (q : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) q ∧ (∀ s, 0 < q s) ∧ Integrable q volume ∧ ∫ s, q s = 1
def translatedLaw (P : Measure ShapeSample) (q : ℝ → ℝ) : Measure (ShapeSample × ℝ) :=
  P.prod (volume.withDensity (fun s => ENNReal.ofReal (q s)))
def translatedCriticalField (x : ShapeSample × ℝ) : CylinderField :=
  translateCylinder x.2 (criticalCylinderField x.1)
def translatedCriticalArea (x : ShapeSample × ℝ) : Measure ℂ :=
  translateArea x.2 (normalizedCylinderArea x.1)

example : drift 2 = 0 := by norm_num [drift]
example : tiltPower 2 = 0 := by norm_num [tiltPower, drift]
example (γ : ℝ) (ω : ShapeSample) :
    L_gamma γ ω = shapeMeasure γ (drift γ) ω univ := rfl
example : shapeLaw univ = 1 := measure_univ
example (a : ℝ) (ω : ShapeSample) (t : ℝ) : 0 ≤ radialDeficit a ω t := by
  unfold radialDeficit
  split_ifs <;> exact MoT.condPos_nonneg _ _ _ _
example (ω : ShapeSample) :
    criticalTotal ω = criticalCylinderMeasure ω univ := rfl

end CriticalFK.S01
