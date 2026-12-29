import CriticalFK.S05DefsRunPinch
import MoT.Anc4Def

/-! Lifted strip measures, their past sigma-algebras and actual marked
outputs. No sigma-finite gauge identity is built into these definitions. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- The radial path is a CONTINUOUS function. On `ℝ → ℝ` with the product
sigma-algebra the field, an integral of the path, and all gauges are not a.e.
measurable, and image measures under them are junk. -/
abbrev Lift := C(ℝ, ℝ) × HField
abbrev LiftSeed := ℝ × RadialPath × RadialPath × HField

def radialLift (γ : ℝ) (disk : Bool) (w : LiftSeed) : Lift :=
  (MoT.Anc.toR (fun u => w.1 + Real.sqrt 2 * (if 0 ≤ u then w.2.1 u.toNNReal
      else w.2.2.1 (-u).toNNReal) +
    (if disk then -drift γ * |u| else drift γ * u)), w.2.2.2)

def liftSeedLaw (γ : ℝ) (disk : Bool) : Measure LiftSeed :=
  (volume.withDensity (fun x => if disk then ENNReal.ofReal (Real.exp (-drift γ * x))
    else 1)).prod (MoT.Lev.wiener.prod
      (MoT.Lev.wiener.prod (gaussField hWin latH)))

def sigmaW (γ : ℝ) : Measure Lift := (liftSeedLaw γ false).map (radialLift γ false)
def sigmaD (γ : ℝ) : Measure Lift := (liftSeedLaw γ true).map (radialLift γ true)

def liftField (l : Lift) : S04.StripField :=
  S03F1.comp quantumStrip Complex.exp l.2 + regular quantumStrip (fun z => l.1 z.re)

def stripPast (v : ℝ) : MeasurableSpace Lift :=
  (⨆ s : {s : ℝ // s ≤ v}, MeasurableSpace.comap (fun l : Lift => l.1 s.val)
    inferInstance) ⊔
  (⨆ φ : {φ : Test quantumStrip // tsupport φ ⊆ {z : ℂ | z.re < v}},
    MeasurableSpace.comap (fun l : Lift => liftField l φ.val) inferInstance)

def translateLift (u : ℝ) (l : Lift) : Lift :=
  (⟨fun v => l.1 (v + u), by fun_prop⟩, S03F1.comp hWin (fun z => (Real.exp u : ℂ) * z) l.2)

def maxGauge (l : Lift) : ℝ := sInf {u | l.1 u = sSup (range l.1)}
def firstHitGauge (k : ℝ) (l : Lift) : ℝ := sInf {u | k ≤ l.1 u}
def quotientLift (l : Lift) : Lift := translateLift (maxGauge l) l
def diskQuotient (γ : ℝ) : Measure Lift :=
  ((sigmaD γ).restrict {l | maxGauge l ∈ Ico 0 1}).map quotientLift

/-- A carrier for extracting components of an infinite parent. The two zero
measures are not asserted to be its quantum measures; only its field and
marked chart are used by `rawCut` and `pulledDisk`. -/
def fieldParent (h : S04.StripField) : MarkedD := (((h, 0, 0), -1), 1)

def wedgeFieldLaw (γ : ℝ) : Measure S04.StripField :=
  (thickField γ 2).map (chg γ quantumStrip Complex.exp)

def wedgeExperiment (γ : ℝ) : Measure (S04.StripField × Geometry) :=
  (wedgeFieldLaw γ).prod (branchLaw (kappa γ))

abbrev CutAtom := ℝ × Bool × Bool × ℝ × D
abbrev CutConfiguration := Measure CutAtom

instance : Inhabited CutAtom := ⟨(0, false, false, 0, ((0, 0, 0), 1))⟩

def cutAtom (c : PinchDisk D) : CutAtom :=
  (c.time, c.side, c.positive, c.perimeter, c.disk)

def observedCuts (e : E) (t : ℝ≥0) : CutConfiguration :=
  Measure.sum fun n => (e.offspring n).elim 0 fun c =>
    if c.time ≤ t then Measure.dirac (cutAtom c) else 0

def familyCuts (e : E) (t : ℝ≥0) (side positive : Bool) : Measure (ℝ × ℝ × D) :=
  ((observedCuts e t).restrict {a | a.2.1 = side ∧ a.2.2.1 = positive}).map
    (fun a => (a.1, a.2.2.2.1, a.2.2.2.2))

def allCutIntensity (γ : ℝ) : Measure CutAtom :=
  ∑ side : Bool, ∑ positive : Bool,
    (markedIntensity γ (K γ) positive).map
      (fun a => (a.1, side, positive, a.2.1, a.2.2))

def poissonCuts (γ : ℝ) (t : ℝ≥0) : Measure CutConfiguration :=
  let I := (allCutIntensity γ).restrict {a | a.1 ≤ t}
  if h : SFinite I then
    letI := h
    (MoT.poissonSeq I).map MoT.pointMeasure
  else 0

def stripDomain (U : Set ℂ) : Set ℂ := S04.compactify ⁻¹' U ∩ points quantumStrip

def TailChart (U : Set ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (points quantumStrip) ∧
  BijOn F (points quantumStrip) (stripDomain U) ∧
  ∀ ε > 0, ∃ R : ℝ, ∀ u ∈ points quantumStrip, R < u.re → ‖F u - u‖ < ε

/-- The points `f_s⁻¹(iy)`, `y ↓ 0`, which approach the tip at time `s` through its
access, seen in the disk chart of the parent (compare `tipPrime`). -/
def tipApproach (d : MarkedD) (g : Geometry) (s : ℝ≥0) (y : ℝ) : ℂ :=
  value (parentChart d (pt (QuantumZipper.fwdMapInv (fun u => g.driver u.toNNReal) s
    (y * Complex.I))))

/-- `F` sends the left end of the strip to the tip access. -/
def TipEnd (d : MarkedD) (g : Geometry) (s : ℝ≥0) (F : ℂ → ℂ) : Prop :=
  ∀ R : ℝ, ∀ᶠ y : ℝ in 𝓝[>] 0, ∃ u ∈ points quantumStrip, u.re < R ∧
    S04.compactify (F u) = tipApproach d g s y

/-- The chart with BOTH ends normalized, p.40: "mapping ends to tip and target".
`TailChart` alone leaves the family `F (log (e^u + b))`, `b` real, that is, an
arbitrary left end. -/
def tailChart (γ : ℝ) (h : S04.StripField) (g : Geometry) (t : ℝ≥0) : ℂ → ℂ :=
  let d := fieldParent h
  let s := completeAt γ d g t
  if hx : ∃ F, TailChart (targetComponent d g s) F ∧ TipEnd d g s F then hx.choose else id

def remainingStrip (γ : ℝ) (h : S04.StripField) (g : Geometry) (t : ℝ≥0) :
    S04.StripField := chg γ quantumStrip (tailChart γ h g t) h

abbrev StripOutput := CutConfiguration × S04.StripField

/-- The marked output as a function of the strip field and the branch. -/
def fieldOutput (γ : ℝ) (t : ℝ≥0) (p : S04.StripField × Geometry) : StripOutput :=
  (observedCuts (pinchRun γ (fieldParent p.1) p.2) t, remainingStrip γ p.1 p.2 t)

def stripOutput (γ : ℝ) (t : ℝ≥0) (p : Lift × Geometry) : StripOutput :=
  (observedCuts (pinchRun γ (fieldParent (liftField p.1)) p.2) t,
    remainingStrip γ (liftField p.1) p.2 t)

def diskOutputMeasure (γ : ℝ) (t : ℝ≥0) : Measure StripOutput :=
  (((sigmaD γ).prod (branchLaw (kappa γ))).restrict
    {p | Survives (pinchRun γ (fieldParent (liftField p.1)) p.2) t}).map (stripOutput γ t)

def productOutputMeasure (γ : ℝ) (t : ℝ≥0) : Measure StripOutput :=
  (poissonCuts γ t).prod ((sigmaD γ).map liftField)

def CutInvariant {V : Type} (γ : ℝ) (f : CutAtom → V) : Prop :=
  ∀ t i p l, RootInvariant γ (fun d => f (t, i, p, l, d))

def SameCutObservations (γ : ℝ) (a b : CutConfiguration) : Prop :=
  ∀ f : CutAtom → ℝ≥0∞, Measurable f → CutInvariant γ f →
    (∫⁻ x, f x ∂a) = ∫⁻ x, f x ∂b

def OutputInvariant (γ : ℝ) (f : StripOutput → ℝ≥0∞) : Prop :=
  ∀ a b h, SameCutObservations γ a b → f (a, h) = f (b, h)

def splitOfLift (γ : ℝ) (l : Lift) : Split :=
  let d := S04.diskState γ (liftField l)
  let x := (S04.arcMeasure d.2.2 (-1) 1 univ).toReal
  (x, (d.2.2 univ).toReal - x)

def diskConstant (γ : ℝ) : ℝ :=
  if h : ∃ C : ℝ, 0 < C ∧ (diskQuotient γ).map (splitOfLift γ) = splitIntensity γ C
  then h.choose else 1

def expMinus (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal))

def fieldPast (v : ℝ) : MeasurableSpace S04.StripField :=
  ⨆ φ : {φ : Test quantumStrip // tsupport φ ⊆ {z : ℂ | z.re < v}},
    MeasurableSpace.comap (fun h : S04.StripField => h φ.val) inferInstance

def WedgeInvariant {V : Type} (γ : ℝ) (f : S04.StripField → V) : Prop :=
  ∀ h h', SameSrf γ (halfSrf (chg γ hWin Complex.log h))
    (halfSrf (chg γ hWin Complex.log h')) → f h = f h'

def recordJumps (e : E) (i : Bool) : RawJumps := fun n =>
  (e.offspring n).bind fun c => if c.side = i then
    some ((c.time : ℝ), if c.positive then c.perimeter else -c.perimeter) else none

def recordPair (γ : ℝ) (e : E) : LengthPath :=
  stablePair γ (recordJumps e false, recordJumps e true)

example (l : Lift) : (fieldParent (liftField l)).2 = 1 := rfl
example (γ : ℝ) (w : LiftSeed) : (radialLift γ false w).2 = w.2.2.2 := rfl
example (γ : ℝ) : OutputInvariant γ (fun _ => 1) := by
  intro a b h hab
  rfl

end CriticalFK.S05
