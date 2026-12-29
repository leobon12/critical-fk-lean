import CriticalFK.I01DefsActual10Helpers
import CriticalFK.I01DefsMainTangents
import CriticalFK.S20DefsPassageData

/-! Joint tangent readings of the main path, of the apertures of its four halves
and of all helper runs in them, pp.182--185. All observables of one base are read
from the SAME lifted sample and extracted together, at all integer shifts of the scale. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.I01

instance : TopologicalSpace S20.TransferKind := ⊥

/-- One helper run seen from one target label, in the units `r, P`. -/
structure HelperReading where
  record : S20.TangentRecord
  available : Bool
  perimeter : ℝ≥0∞
  offset : EReal
  executed : ℝ≥0∞
  seedDistance : ℝ≥0∞
  consumption : ℝ≥0∞
  source : Fin 2 → ℝ≥0∞
  ladder : ℝ≥0∞

def HelperReading.tuple (x : HelperReading) :=
  (x.record,x.available,x.perimeter,x.offset,x.executed,x.seedDistance,x.consumption,
    x.source,x.ladder)
instance : TopologicalSpace HelperReading := TopologicalSpace.induced HelperReading.tuple inferInstance
instance : MeasurableSpace HelperReading := MeasurableSpace.comap HelperReading.tuple inferInstance

/-- `margin K` is the least distance of the label to both list ends from the
crossing (both states) up to distance `K+1` units from the base. -/
structure ApertureReading (d : ℕ) where
  kind : S20.TransferKind
  crossing : ℝ≥0∞
  margin : ℕ → ℝ≥0∞
  helper : Fin (2*d) → HelperReading

def ApertureReading.tuple {d : ℕ} (x : ApertureReading d) :=
  (x.kind,x.crossing,x.margin,x.helper)
instance {d : ℕ} : TopologicalSpace (ApertureReading d) :=
  TopologicalSpace.induced ApertureReading.tuple inferInstance
instance {d : ℕ} : MeasurableSpace (ApertureReading d) :=
  MeasurableSpace.comap ApertureReading.tuple inferInstance

/-- The main record, and one aperture for each coordinate and time direction
(`true` = past). -/
structure BaseReading (d : ℕ) where
  main : S20.TangentRecord
  aperture : Fin 2 → Bool → ApertureReading d

def BaseReading.tuple {d : ℕ} (x : BaseReading d) := (x.main,x.aperture)
instance {d : ℕ} : TopologicalSpace (BaseReading d) :=
  TopologicalSpace.induced BaseReading.tuple inferInstance
instance {d : ℕ} : MeasurableSpace (BaseReading d) :=
  MeasurableSpace.comap BaseReading.tuple inferInstance

abbrev PassageArray (d : ℕ) := ℤ → Fin d → BaseReading d

def noReading : HelperReading :=
  ⟨S20.zeroTangent,false,0,0,0,∞,∞,fun _ => ∞,∞⟩

/-- Distance of `y` to the nearest original slot which run `k` consumes. -/
def consumptionDistance {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (u k y : ℕ) : ℝ≥0∞ :=
  let J := z.trace.fillingAt u
  ⨅ (x : ℕ) (_ : x < J.1 ∧ ((helperPolygons z t u k).place x).isSome ∧
      (helperPolygons z t u (k+1)).place x = none),
    ENNReal.ofReal (S20.cyclicSeparation J.1 y x)

/-- Least error between a descending record of the run (before it stops) and the
depth of the target label on the same side. -/
def Charge.ladderError (q : Charge) : ℝ≥0∞ :=
  ⨅ (c : Fin 2) (v : ℕ) (_ : 0 < v ∧ v ≤ q.run.trace.steps.length ∧
      ∀ w < v, q.run.path q.tail v c < q.run.path q.tail w c),
    ENNReal.ofReal |((-q.run.path q.tail v c : ℤ) : ℝ) -
      ((if c = 0 then q.leftDepth else q.rightDepth : ℕ) : ℝ)|

def helperReading {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (r P : ℝ) (a : Fin d)
    (coordinate : Fin 2) (past : Bool) (k : ℕ) : HelperReading :=
  let T := z.trace
  let H := T.label (t a).toNat coordinate
  let A := T.aperture H past (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)
  match (if A.kind = .none ∨ A.kind = .initialWall then none else T.apertureSlot A.step H) with
  | none => noReading
  | some y =>
    let J := T.fillingAt A.step
    let P' := ENNReal.ofReal P
    let near := match seedSlot z t A.step k with
      | none => ∞ | some x => ENNReal.ofReal (S20.cyclicSeparation J.1 y x) / P'
    let eaten := consumptionDistance z t A.step k y / P'
    match chargeAt z t r a coordinate past k with
    | none => { noReading with seedDistance := near, consumption := eaten }
    | some q =>
      { record := S20.observeTangent (q.run.path q.tail) 0 r P
        available := true
        perimeter := (q.run.filling.1 : ℝ≥0∞) / P'
        offset := (((q.offset : ℝ) / P : ℝ) : EReal)
        executed := (q.run.trace.steps.length : ℝ≥0∞) / ENNReal.ofReal r
        seedDistance := near
        consumption := eaten
        source := fun i => ((if i = 0 then q.leftDepth else q.rightDepth : ℕ) : ℝ≥0∞) / P'
        ladder := q.ladderError / P' }

def apertureReading {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (r P : ℝ) (a : Fin d)
    (coordinate : Fin 2) (past : Bool) : ApertureReading d :=
  let T := z.trace
  let b := (t a).toNat
  let H := T.label b coordinate
  let A := T.aperture H past (if past then b - ⌈r⌉₊ else b + ⌈r⌉₊)
  { kind := A.kind
    crossing := ENNReal.ofReal |(b : ℝ) - A.step| / ENNReal.ofReal r
    margin := fun K => if A.kind = .none then 0 else
      ⨅ (u : ℕ) (_ : u ≤ T.steps.length ∧
          if past then A.step ≤ u ∧ (u : ℝ) + (K+1)*r ≤ b
          else (b : ℝ) + (K+1)*r ≤ u ∧ u ≤ A.step+1),
        ENNReal.ofReal (min |((T.height u - H : ℤ) : ℝ)| |((H - T.floor u : ℤ) : ℝ)| / P)
    helper := fun k => helperReading z t r P a coordinate past k }

/-- The reading at one sampled level, together with all its integer shifts. -/
def passageReading (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (x : (HelperSample × (Fin c.moment → ℤ)) × ℤ) : PassageArray c.moment := fun h a =>
  let y := Real.log c.shellRatio * ((x.2 + h : ℤ) : ℝ)
  let r := S20.tangentTime s y
  let P := S20.tangentPerimeter s y
  { main := S20.observeTangent (labelPath x.1.1.main) (x.1.2 a) r P
    aperture := apertureReading x.1.1 x.1.2 r P a }

def passageArrayLaw (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ) : Measure (PassageArray c.moment) :=
  (S20.typicalLaw c (helperExperiment c buffers s interval) n).map (passageReading c (s n))

/-- Only convergence of the finite readings. Protected apertures, interference,
absolute continuity and the exclusions of P10.13 are conclusions, not clauses. -/
def IsPassageExtraction (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (ν : Measure (PassageArray c.moment)) : Prop :=
  StrictMono φ ∧ IsProbabilityMeasure ν ∧
    S03.WeakLimit (fun n => passageArrayLaw c buffers s interval (φ n)) ν

/-- The unique positive half, if there is exactly one. -/
def positiveHalf (w : S20.TangentRecord) : S21.Bit :=
  if h : ∃ b, S20.TangentPositive w b ∧ ∀ b', b' ≠ b → S20.TangentDip w b' then h.choose
  else default

/-- The earliest prescription at distance zero from the target label. -/
def nearHelper {d : ℕ} (g : ApertureReading d) : Option (Fin (2*d)) :=
  if h : ∃ k : ℕ, ∃ hk : k < 2*d, (g.helper ⟨k,hk⟩).seedDistance = 0 then
    some ⟨Nat.find h, (Nat.find_spec h).choose⟩ else none

/-- The earliest run before it which consumes a slot at distance zero. -/
def interferingHelper {d : ℕ} (g : ApertureReading d) : Option (Fin (2*d)) :=
  if h : ∃ k : ℕ, ∃ hk : k < 2*d, (g.helper ⟨k,hk⟩).consumption = 0 ∧
      ∃ j, nearHelper g = some j ∧ k < j.val then
    some ⟨Nat.find h, (Nat.find_spec h).choose⟩ else none

/-- The selected observation of pp.183--185, a deterministic function of the
jointly extracted reading. The margin is the limit `K → ∞` of the least distances. -/
def passageOf {d : ℕ} (x : BaseReading d) : S20.PassageObservation :=
  let b := positiveHalf x.main
  let g := x.aperture b.coordinate (!b.forward)
  let near := ((nearHelper g).map g.helper).getD noReading
  let early := interferingHelper g
  let charged := (early.map g.helper).getD noReading
  { main := x.main
    helper := near.record
    transfer := g.kind
    protectedDirection := b
    crossingDistance := g.crossing
    exteriorMargin := ⨆ K, g.margin K
    helperStartPerimeter := near.perimeter
    helperStartOffset := near.offset.toReal
    helperExecutedTime := near.executed
    accessible := decide (S20.ExactlyOnePositive x.main) && near.available && early.isNone
    earlierConsumption := early.isSome
    sourceDistances := charged.source
    ladderError := charged.ladder }

/-- The tangent system of base `a` along one extraction, with nothing free. -/
def passageSystem (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (ν : Measure (PassageArray c.moment)) (a : Fin c.moment) : S20.TangentSystem HelperSample where
  scales := c
  mainExperiment := helperExperiment c buffers (s ∘ φ) (interval ∘ φ)
  limitLaw := ν.map fun x => passageOf (x 0 a)
  shiftLaw := ν.map fun x h a => (x h a).main
  nearLinkEvent n M C := {z |
    let y := Real.log c.shellRatio * z.2
    ∃ (q : ℤ) (i j : Fin 2), 0 ≤ q ∧ (q : ℝ) ≤ (s (φ n)).T ∧
      S20.EndpointNearLink (labelPath z.1.1.main) (z.1.2 a) q i j
        (M * S20.tangentTime (s (φ n)) y) (C * S20.tangentPerimeter (s (φ n)) y)}
  passageLaw n := (S20.typicalLaw c (helperExperiment c buffers (s ∘ φ) (interval ∘ φ)) n).map
    fun z => passageOf (passageReading c (s (φ n)) z 0 a)

/-- The sparse system of Lemma 11.1 on the whole sequence. Its tests read only
the experiment and the helpers; the limit entries are not used by them. -/
def actualSparseSystem (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) : S20.SparseSystem HelperSample where
  tangents :=
    { scales := c
      mainExperiment := helperExperiment c buffers s interval
      limitLaw := 0
      shiftLaw := 0
      nearLinkEvent := fun _ _ _ => ∅
      passageLaw := fun _ => 0 }
  helpers n x i a := actualSparseHelper c (s n) x i a

theorem passageOf_main {d : ℕ} (x : BaseReading d) : (passageOf x).main = x.main := rfl

end CriticalFK.I01
