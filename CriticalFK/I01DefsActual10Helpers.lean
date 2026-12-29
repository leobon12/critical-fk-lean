import CriticalFK.I01DefsActual10Traces
import CriticalFK.I01DefsAddressScales
import CriticalFK.S20DefsSparse
import CriticalFK.S20DefsHelpers

/-! The adaptive queries of Sections 10.3 and 11.1 on the SAME balanced disk,
pp.182--185 and 197--198. The only new randomness is a finite tape: own fair coins and
an own raw continuation for each prescription of each offspring disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace CriticalFK.I01

/-- Coins and continuation of one helper run. -/
structure RunTape where
  coins : List Bool
  tail : List S08.RawMove
  deriving Countable

/-- The balanced sample of the main experiment with the tapes of the helpers. -/
structure HelperSample where
  main : FiniteBalancedSample
  tape : List RunTape
  deriving Countable

instance : MeasurableSpace HelperSample := ⊤
instance : DiscreteMeasurableSpace HelperSample := ⟨fun _ => trivial⟩

/-- A length which suffices for every polygon in the disk: a perimeter is at
most the number of darts. -/
def tapeLength (z : FiniteBalancedSample) : ℕ :=
  (Finset.range (Nat.card (S03.DiskDart z.disk.1) + z.1 + 1)).sup F14.segmentBudget

def coinLaw : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true

/-- For given main sample: independent tapes, one for each pair (offspring disk,
prescription). The bases are not used. -/
def helperTapes (d : ℕ) (z : FiniteBalancedSample) : Measure HelperSample :=
  (Measure.pi fun _ : Fin ((z.word.length+1)*(2*d)) =>
    (Measure.pi fun _ : Fin (S03.diskLoops z.disk.1) => coinLaw).prod
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde (tapeLength z))).map fun w =>
        ⟨z, List.ofFn fun i => ⟨List.ofFn (w i).1, List.ofFn (w i).2⟩⟩

def helperLaw (d p : ℕ) : Measure HelperSample :=
  (finiteBalancedLaw p).bind (helperTapes d)

def labelPath (z : FiniteBalancedSample) : S20.IntegerPath :=
  fun t a => z.path t a + if a = 1 then (z.1 : ℤ) - 1 else 0

/-- The contradiction experiment of Section 11 on the enlarged space. Bad times,
candidates and sizes are those of `mainExperiment`. -/
def helperExperiment (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) : S20.MainExperiment HelperSample where
  original n := helperLaw c.moment (s n).p
  path _ z := labelPath z.main
  bad n z := mainBad c buffers (s n) (interval n) z.main
  candidates n := mainCandidates c (s n) (interval n)
  parameters := s

def HelperSample.trace (z : HelperSample) : SegmentTrace := balancedTrace z.main.code

/-- Label `h` or `b` at time `t`. -/
def SegmentTrace.label (T : SegmentTrace) (t : ℕ) (a : Fin 2) : ℤ :=
  if a = 0 then T.height t else T.floor t

section Schedule
variable {d : ℕ} (z : HelperSample) (t : Fin d → ℤ)

/-- Prescription `k` asks for `h` at base `k/2` (k even) or for `b` (k odd). The
slot is `none` if the label is not on the boundary which is passed to child `u`. -/
def seedSlot (u k : ℕ) : Option ℕ :=
  if h : k / 2 < d then
    z.trace.apertureSlot u (z.trace.label (t ⟨k/2,h⟩).toNat (if k % 2 = 0 then 0 else 1))
  else none

def runTape (d : ℕ) (u k : ℕ) : RunTape := z.tape[u*(2*d)+k]?.getD ⟨[],[]⟩

/-- Unexplored polygons of offspring disk `u` before prescription `k`. -/
def helperPolygons (u k : ℕ) : PolygonState :=
  polygonsBefore (z.trace.fillingAt u) (seedSlot z t u) (fun i => (runTape z d u i).coins) k

def scheduledRun (u k : ℕ) : Option HelperRun :=
  helperRun (z.trace.fillingAt u) (seedSlot z t u) (fun i => (runTape z d u i).coins) k

end Schedule

/-- Raw increments of a run, continued by its tape after the stopping time. -/
def HelperRun.increment (r : HelperRun) (tail : List S08.RawMove) (i : ℕ) : S08.RawMove :=
  match r.trace.steps[i]? with
  | some x => S08.forgetStep x.1
  | none => tail[i-r.trace.steps.length]?.getD (.left,0)

def HelperRun.path (r : HelperRun) (tail : List S08.RawMove) : S20.IntegerPath :=
  fun t a => ∑ i ∈ Finset.range t.toNat,
    if (r.increment tail i).1 = (if a = 0 then .left else .right)
    then (r.increment tail i).2 else 0

/-- Everything read at the start of run `k` about one target label: the child
`u`, the slot `y` of the label in it, the run, and the slot of the label in the polygon
of the run (counted in the polygon's own order). -/
structure Charge where
  aperture : Aperture
  slot : ℕ
  before : PolygonState
  run : HelperRun
  tail : List S08.RawMove
  position : ℕ

/-- Follow the label `H` of base `a` from distance `r` to its aperture, take the
offspring disk there, and look at prescription `k` in it. `none` is a genuinely
failed query: no aperture, an initial wall, a consumed slot or another polygon. -/
def chargeAt {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (r : ℝ) (a : Fin d)
    (coordinate : Fin 2) (past : Bool) (k : ℕ) : Option Charge := do
  let T := z.trace
  let H := T.label (t a).toNat coordinate
  let A := T.aperture H past (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)
  if A.kind = .none ∨ A.kind = .initialWall then none else do
    let y ← T.apertureSlot A.step H
    let q ← scheduledRun z t A.step k
    let x ← (helperPolygons z t A.step k).place y
    if x.1 = q.key then
      some ⟨A,y,helperPolygons z t A.step k,q,(runTape z d A.step k).tail,x.2⟩ else none

namespace Charge
variable (q : Charge)

/-- Directed distances in the starting polygon from the first slot of the run to
the target: along the side `h` (counterclockwise) and along the side `b`. -/
def leftDepth : ℕ := (q.position + q.run.filling.1 - q.run.slot) % q.run.filling.1
def rightDepth : ℕ := (q.run.slot + q.run.filling.1 - q.position) % q.run.filling.1
/-- Signed distance from the first slot to the target, the shorter way. -/
def offset : ℤ := if q.leftDepth ≤ q.rightDepth then q.leftDepth else -(q.rightDepth : ℤ)

def placement (J : S08.Filling) : S21.ChargePlacement where
  available := true
  pending := true
  cyclicOrderPreserved := true
  leftMargin := q.before.margin J q.slot false
  rightMargin := q.before.margin J q.slot true
  leftDepth := q.leftDepth
  rightDepth := q.rightDepth
  originOffset := q.offset

end Charge

def noHelper : S21.HelperObservation :=
  ⟨⟨false,false,false,0,0,0,0,0⟩, 0, fun i => Fin.elim0 i, 0, 0, 0⟩

/-- Observation of one charge. The name of the
filling is the number of its main step, so two bases use the same filling exactly
if they use the same step. -/
def Charge.observation (q : Charge) (J : S08.Filling) : S21.HelperObservation where
  placement := q.placement J
  horizon := F14.segmentBudget q.run.filling.1
  moves i := ((if (q.run.increment q.tail i).1 = .left then 0 else 1),
    (q.run.increment q.tail i).2)
  filling := q.aperture.step
  center := q.slot
  circumference := J.1

/-- The time direction of the main positive half is a finite part of the tag.
It is stored in the entry which the kind of the test does not use. -/
def tagPast {d : ℕ} (g : S21.AuxiliaryTag d) : Bool :=
  match g.kind with
  | .obstruction => g.originBit.forward
  | .origin => decide (g.side = 0)

/-- Reader of a tag: seed index `2a` or `2a+1` names the target label of base `a`,
the path index names the prescription. Other indices are not queries. -/
def taggedHelper {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (r : ℝ) (a : Fin d)
    (g : S21.AuxiliaryTag d) : S21.HelperObservation :=
  if g.seed.val / 2 = a.val ∧ g.path.val < 2*d then
    match chargeAt z t r a (if g.seed.val % 2 = 0 then 0 else 1) (tagPast g) g.path.val with
    | none => noHelper
    | some q => q.observation (z.trace.fillingAt q.aperture.step)
  else noHelper

/-- The observation of Lemma 11.1 on the actual lifted sample. -/
def actualWitness (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (x : HelperSample × (Fin c.moment → ℤ)) : S21.WitnessObservation c.moment where
  main := labelPath x.1.main
  base := x.2
  helper a i g := taggedHelper x.1 x.2 ((S20.shellScales c s).r i) a g

/-- The same readings in the record of Section 10. -/
def actualSparseHelper (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (x : HelperSample × (Fin c.moment → ℤ)) (i : ℤ) (a : Fin c.moment) :
    S20.HelperObservation c.moment :=
  let o := fun g => taggedHelper x.1 x.2 ((S20.shellScales c s).r i.toNat) a g
  { path := fun g => (o g).X
    placement := fun g => (o g).placement
    filling := fun g => (o g).filling
    position := fun g => (o g).center
    circumference := fun g => (o g).circumference
    duration := fun g => (o g).horizon }

theorem taggedHelper_wrong_seed {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (r : ℝ)
    (a : Fin d) (g : S21.AuxiliaryTag d) (h : g.seed.val / 2 ≠ a.val) :
    taggedHelper z t r a g = noHelper := by simp [taggedHelper, h]

theorem labelPath_difference (z : FiniteBalancedSample) (t u : ℤ) (a : Fin 2) :
    labelPath z t a - labelPath z u a = z.path t a - z.path u a := by simp [labelPath]

end CriticalFK.I01
