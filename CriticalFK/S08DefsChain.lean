import CriticalFK.S08DefsCuts
import CriticalFK.S01DefsCylinder
import CriticalFK.S05Defs

/-! Translation Palm coordinates and the precise missing subcritical-CLE
interface. `SimpleCLEFamily` characterizes supplied laws by Brownian soups;
it does not posit any Palm identity, span estimate or endpoint convergence. -/
noncomputable section
open MeasureTheory Set Filter IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

abbrev OpenDisk := Metric.ball (0 : ℂ) 1
abbrev InteriorMap := C(OpenDisk, ℂ)

def openExtension (f : InteriorMap) (z : ℂ) : ℂ :=
  if h : z ∈ Metric.ball (0 : ℂ) 1 then f ⟨z, h⟩ else 0

def RiemannMapAtZero (η : ST3.Loop) (f : InteriorMap) : Prop :=
  DifferentiableOn ℂ (openExtension f) (Metric.ball 0 1) ∧ Function.Injective f ∧
  OnePoint.some '' Set.range f = ST3.loopInterior η ∧
  openExtension f 0 = 0 ∧ (deriv (openExtension f) 0).im = 0 ∧
  0 < (deriv (openExtension f) 0).re

def interiorMap (η : ST3.Loop) : InteriorMap :=
  if h : ∃ f, RiemannMapAtZero η f then h.choose else 0

def conformalRadius (η : ST3.Loop) : ℝ := ‖deriv (openExtension (interiorMap η)) 0‖
def logRadius (η : ST3.Loop) : ℝ := Real.log (conformalRadius η)
def normalizedMap (η : ST3.Loop) : InteriorMap := (conformalRadius η)⁻¹ • interiorMap η

def loopSpan (η : ST3.Loop) : ℝ :=
  sSup ((fun z : ℂ => |Real.log ‖z‖ - logRadius η|) ''
    {z | OnePoint.some z ∈ η.trace})

def surroundsZero (η : ST3.Loop) : Prop := OnePoint.some (0 : ℂ) ∈ ST3.loopInterior η

def nextDrop (Γ : ST3.LoopCollection) (η : ST3.Loop) : ℝ :=
  sInf {u : ℝ | 0 < u ∧ ∃ i : ST3.Occurrence Γ,
    surroundsZero (ST3.occurrenceLoop i) ∧
    u = logRadius η - logRadius (ST3.occurrenceLoop i)}

abbrev ChainShape := InteriorMap × ℝ × ℝ

def chainCampbell (ν : Measure ST3.LoopCollection) : Measure (ℝ × ChainShape) :=
  ν.bind fun Γ => Measure.sum (fun i : ST3.Occurrence Γ =>
    let η := ST3.occurrenceLoop i
    if surroundsZero η then Measure.dirac
      (logRadius η, normalizedMap η, loopSpan η, nextDrop Γ η) else 0)

def chainIntensity (ν : Measure ST3.LoopCollection) : ℝ :=
  ((chainCampbell ν) {x | x.1 ∈ Ico 0 1}).toReal

def chainShapeLaw (ν : Measure ST3.LoopCollection) : Measure ChainShape :=
  let μ := (chainCampbell ν).restrict {x | x.1 ∈ Ico 0 1}
  (μ univ)⁻¹ • μ.map Prod.snd

/-- The Brownian-soup intensity multiplier for simple CLE_kappa. -/
def centralCharge (κ : ℝ) : ℝ := (3 * κ - 8) * (6 - κ) / (2 * κ)

/-- General construction specification, because ST3 currently publishes only
CLE4. All generations are retained and the entire prior history is conditioned
on. No convergence or geometric estimate is an assumption of this predicate. -/
def SoupNestedLaw (κ : ℝ) (U : Set ST3.Sphere)
    (ν : Measure ST3.LoopCollection) : Prop :=
  ∃ P : Measure ST3.NestingSample, IsProbabilityMeasure P ∧ P.map Prod.snd = ν ∧
    (∀ n (f : ST3.Loop → ℝ≥0∞), Measurable f →
      ∀ A : Set (Fin n → ST3.LoopCollection × ST3.LoopCollection), MeasurableSet A →
      (∫⁻ ω in ST3.pastEvent n A, ST3.expNeg (ST3.loopSum (ω.1 n).1 f) ∂P) =
      ∫⁻ ω in ST3.pastEvent n A, ST3.expNeg
        (ENNReal.ofReal (centralCharge κ) * ST3.brownianLoopIntegral
          (ST3.stageDomain U ω.1 n) (fun η => 1 - ST3.expNeg (f η))) ∂P) ∧
    ∀ᵐ ω ∂P,
      (∀ n, ST3.IsOuterBoundaryCollection (ω.1 n).1 (ω.1 n).2 ∧
        (ω.1 n).2.IsSimpleDisjoint ∧ ∀ i : ST3.Occurrence (ω.1 n).2,
          (ST3.occurrenceLoop i).trace ⊆ ST3.stageDomain U ω.1 n) ∧
      ST3.IsAllGenerations ω.1 ω.2 ∧ ω.2.IsSimpleDisjoint

def SimpleCLEFamily (ν νdisk : ℝ → Measure ST3.LoopCollection) : Prop :=
  ν 4 = (ST3.cle4Law : Measure ST3.LoopCollection) ∧
  νdisk 4 = (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) ∧
  ∀ κ ∈ Ioc (8 / 3 : ℝ) 4,
    SoupNestedLaw κ (ST3.disk 1) (νdisk κ) ∧
    ∃ νR : ℕ → Measure ST3.LoopCollection,
      (∀ n : ℕ, SoupNestedLaw κ (ST3.disk ((n : ℝ) + 1)) (νR n)) ∧
      S03.WeakLimit νR (ν κ)

/-- Palm lateral length in the very same Section 4 boundary units. -/
def lateralLength (γ : ℝ) (ω : S01.ShapeSample) (a : ChainShape) : ℝ :=
  (S04.stripLength γ (MoT.chg γ quantumStrip
    (fun z => openExtension a.1 (S04.compactify z))
    (S01.chargedCylinder (ST2.QGamma γ) (S01.lateralField ω))) univ).toReal

/-- Actual seam length after radial and area normalization. -/
def seamLength (γ t : ℝ) (ω : S01.ShapeSample) (a : ChainShape) : ℝ :=
  let h := if γ = 2 then S01.criticalCylinderField ω else S01.cylinderField γ ω
  (S04.stripLength γ (MoT.chg γ quantumStrip
    (fun z => (Real.exp t : ℂ) * openExtension a.1 (S04.compactify z))
    (S01.chargedCylinder (ST2.QGamma γ) h)) univ).toReal

def totalCylinderArea (γ : ℝ) (ω : S01.ShapeSample) : ℝ :=
  (if γ = 2 then S01.criticalTotal ω else S01.L_gamma γ ω).toReal

def radialExtreme (upper : Bool) (γ t w : ℝ) (ω : S01.ShapeSample) : ℝ :=
  let A := S01.radialDeficit (S01.drift γ) ω '' Icc (t - w) (t + w)
  if upper then sSup A else sInf A

def palmShapeInput (ν : Measure ST3.LoopCollection) : Measure (S01.ShapeSample × ChainShape) :=
  S01.shapeLaw.prod (chainShapeLaw ν)

def tiltedPalmInput (γ : ℝ) (ν : Measure ST3.LoopCollection) :
    Measure (S01.ShapeSample × ChainShape) :=
  (palmShapeInput ν).withDensity
    (fun x => if γ = 2 then 1 else S01.tiltDensity γ x.1)

def seamCampbell (γ : ℝ) (ν : Measure ST3.LoopCollection) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (chainIntensity ν) •
    (volume.prod (tiltedPalmInput γ ν)).map
      (fun x => (x.1, seamLength γ x.1 x.2.1 x.2.2))

def momentIntegrand (γ p T : ℝ) (ν : Measure ST3.LoopCollection) : ℝ :=
  ∫ x, (seamLength γ (T / p ^ 2) x.1 x.2) ^ p ∂tiltedPalmInput γ ν

/-- Order of the two limits is part of the type, not informal prose. -/
def EndpointSequence (γ : ℕ → ℝ) : Prop :=
  (∀ n, S04.Subcritical (γ n)) ∧ Tendsto γ atTop (𝓝 2)

/-- Unknown subcritical multiplier selected only when the actual cut identity
holds. P5.9a proves existence; P5.9c computes this number. -/
def cutConstant (ν νdisk : ℝ → Measure ST3.LoopCollection) (γ : ℝ) : ℝ :=
  if h : ∃ C : ℝ, 0 < C ∧ CutIdentity γ C (ST2.subcriticalLaw γ)
      (ν (γ ^ 2)) (νdisk (γ ^ 2)) then h.choose else 0

def cutWindow (K W c C ε : ℝ) : Set CutRecord :=
  {r | |logRadius r.1.2.2.1| ≤ K ∧ loopSpan r.1.2.2.1 ≤ W ∧
    r.2.1 ∈ pairWindow c C ε}

def greenIntegrand (T : ℝ) : ℝ :=
  ∫ ω, Real.exp (-S01.radialDeficit 0 ω T) ∂S01.shapeLaw

example : centralCharge 4 = 1 := by norm_num [centralCharge]
example (f : InteriorMap) : openExtension f 0 = f ⟨0, by simp⟩ := by simp [openExtension]
example (ω : S01.ShapeSample) : totalCylinderArea 2 ω = (S01.criticalTotal ω).toReal := by
  simp [totalCylinderArea]

end CriticalFK.S08
