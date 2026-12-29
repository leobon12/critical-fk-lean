import CriticalFK.I01DefsActual10Helpers
import CriticalFK.S20DefsReference

/-! The buffered record of Section 10.4 read from one explored segment, its
omitted-data buffers, its regular set and its elementary reference, pp.185--189.
Everything depends on the sizes only through the units `r` and `P`. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.I01

abbrev PassageRecord := S20.BufferedRecord S20.DiskPayload

/-- One of the finitely specified test types with its cutoffs, fixed before all
sizes. `kind = none`: all four halves dip. Otherwise `half` is the protected half.
A final survivor has the local type `negative`, p.187. -/
structure PassageCase where
  regime : S20.RecordRegime
  bound : ℚ
  kind : S20.TransferKind
  half : S21.Bit
  prescription : ℕ

def PassageCase.Valid (e : PassageCase) (d : ℕ) : Prop :=
  e.regime.Valid ∧ 0 < e.bound ∧ e.kind ≠ .survivor ∧ e.prescription < 2*d ∧
  (e.kind = .positive ∨ e.kind = .initialWall → e.half.forward = false) ∧
  (e.kind = .negative → e.half.forward = true)

def PassageCase.hasHelper (e : PassageCase) : Bool :=
  decide (e.kind = .positive ∨ e.kind = .negative)
def PassageCase.tags (e : PassageCase) : S20.RecordTags :=
  ⟨e.kind, e.half.coordinate, e.half.forward, false, false, e.prescription⟩

section Cuts
variable (e : PassageCase) (r P : ℝ)
def innerCut : ℕ := ⌊(e.regime.eta : ℝ)*r⌋₊
def outerCut (forward : Bool) : ℕ :=
  ⌊((if forward then e.regime.outerAfter else e.regime.outerBefore : ℚ) : ℝ)*r⌋₊
def helperInner : ℕ := ⌊(e.regime.helperEta : ℝ)*r⌋₊
def helperOuterCut : ℕ := ⌊(e.regime.helperOuter : ℝ)*r⌋₊
def seamNear : ℕ := ⌈(e.regime.v : ℝ)*P⌉₊
def seamFar : ℕ := ⌊(e.regime.D : ℝ)*P⌋₊
def recordBound : ℕ := ⌈(e.bound : ℝ)*P⌉₊
end Cuts

/-- What the reader sees: a main segment with its tested time, the designated
aperture, and the selected run in it with its target. -/
structure PassageView where
  trace : SegmentTrace
  base : ℕ
  aperture : Aperture
  charge : Option Charge

def PassageView.label (w : PassageView) (e : PassageCase) : ℤ :=
  w.trace.label w.base e.half.coordinate

/-- The survivor has the local type of a loss aperture. -/
def PassageView.Fits (w : PassageView) (e : PassageCase) : Prop :=
  (if w.aperture.kind = .survivor then .negative else w.aperture.kind) = e.kind ∧
  (e.hasHelper = true → w.charge.isSome)

/-- A step with its complete filling; incidence names are added separately. -/
def plainMove (x : F14.Step × S20.DiskPayload) : S20.RetainedMove S20.DiskPayload :=
  ⟨x.1,x.2,[],[],[],[]⟩

def SegmentTrace.block (T : SegmentTrace) (lo n : ℕ) (first : ℤ) : S20.RawBlock S20.DiskPayload :=
  ⟨first, ((T.steps.drop lo).take n).map plainMove⟩

/-- Runs of ring `u` in the order of the outer corners `v_0, v_1, ...` (corner
`v_m` carries run `m`), and the number of the corner with label `H`. -/
def SegmentTrace.seam (T : SegmentTrace) (u : ℕ) (H : ℤ) : List ℕ × ℕ :=
  match T.steps[u]?.map Prod.fst with
  | some (.face .left runs) => (runs, (T.height u + runs.length - 1 - H).toNat)
  | some (.face .right runs) => (runs.reverse, (T.floor u - H).toNat)
  | _ => ([],0)

def seamChunk (runs : List ℕ) (lo n : ℕ) (anchor : ℤ) : S20.SeamChunk :=
  ⟨anchor, 0, (runs.drop lo).take n, [], [], [], []⟩

/-- Distance from the first slot of the run to the slot at label `L`, on the side
`h` (counterclockwise) or on the side `b`. -/
def Charge.anchorDistance (q : Charge) (T : SegmentTrace) (L : ℤ) (ccw : Bool) : ℕ :=
  match (T.apertureSlot q.aperture.step L).bind q.before.place with
  | none => 0
  | some x => if x.1 = q.run.key then
      (if ccw then x.2 + q.run.filling.1 - q.run.slot else q.run.slot + q.run.filling.1 - x.2) %
        q.run.filling.1 else 0

/-- The retained record without incidence names, p.186. In a ring the inner slot
number grows with the outer label, in a loss aperture it decreases. -/
def passageRecord (e : PassageCase) (r P : ℝ) (w : PassageView) : PassageRecord :=
  let T := w.trace
  let H := w.label e
  let i := innerCut e r
  let q := if e.hasHelper then w.charge else none
  let near : ℤ := seamNear e P
  let up : ℤ := if e.kind = .positive then near else -near
  { before := T.block (w.base - outerCut e r false) (outerCut e r false - i) (-(outerCut e r false : ℤ))
    after := T.block (w.base + i) (outerCut e r true - i) i
    mainOffsets := fun j a => T.path ((w.base : ℤ) + if j = 0 then -(i : ℤ) else i) a - T.path w.base a
    seam := if e.kind = .positive then
        let g := T.seam w.aperture.step H
        let n := seamFar e P - seamNear e P + 1
        some (seamChunk g.1 (g.2 - seamFar e P) n (-(seamFar e P : ℤ)),
          seamChunk g.1 (g.2 + seamNear e P) n (seamNear e P))
      else none
    directIntervals := []
    helper := q.map fun q => q.run.trace.block (helperInner e r)
      (helperOuterCut e r - helperInner e r) (helperInner e r)
    helperOffsets := fun a => (q.map fun q => q.run.path q.tail (helperInner e r) a +
      (q.anchorDistance T (H + if a = 0 then up else -up) (decide (a = 0)) : ℤ)).getD 0
    tags := e.tags }

/-- Data which fail every buffer condition. -/
def failedBuffers : S20.BufferData := ⟨0,0,0,fun _ => 0,0,0,0,0,0,0,0⟩

/-- Least value of an integer function on a finite interval of states, or a default. -/
def leastOn (lo hi : ℕ) (f : ℕ → ℤ) (default : ℤ) : ℤ :=
  if h : (Finset.Icc lo hi).Nonempty then (Finset.Icc lo hi).inf' h f else default

/-- Omitted-data observations of p.186. Clearances: 0 and 1, both list ends to the
label over the omitted protected interval, outer cut included; 2, the label to
the ends of the aperture (or of the wall); 3, the width of the list in the window
beyond the tested values. The last entry of a run which is too short is zero. -/
def buffersOf (e : PassageCase) (r P : ℝ) (grid : ℕ) (w : PassageView) : S20.BufferData :=
  if ¬ w.Fits e then failedBuffers else
  let T := w.trace
  let H := w.label e
  let t := w.base
  let A := w.aperture
  let W := T.steps.length
  let big : ℤ := ⌈((e.regime.exterior : ℝ) + e.regime.inset + 1) * P⌉ + 1
  let lo := if e.half.forward then t + outerCut e r true else
    if A.kind = .initialWall then 0 else A.step + 1
  let hi := if e.half.forward then A.step else t - outerCut e r false
  let ends := fun u => min |H - T.height u| |H - T.floor u|
  let q := if e.hasHelper then w.charge else none
  { centralOscillation := (Finset.Icc (-(innerCut e r : ℤ)) (innerCut e r)).sup fun j =>
      (Finset.univ : Finset (Fin 2)).sup fun a => (T.path (t+j) a - T.path t a).natAbs
    helperOscillation := (q.map fun q => (Finset.range (helperInner e r + 1)).sup fun j =>
      (Finset.univ : Finset (Fin 2)).sup fun a => (q.run.path q.tail j a).natAbs).getD 0
    helperDisplacement := (q.map Charge.offset).getD 0
    outerClearance := fun j =>
      if j = 3 then leastOn (t - outerCut e r false) (t + outerCut e r true)
        (fun u => T.height u - T.floor u) 0 - 2 * recordBound e P
      else if e.kind = .none then big
      else if j = 0 then leastOn lo hi (fun u => T.height u - H) big
      else if j = 1 then leastOn lo hi (fun u => H - T.floor u) big
      else if A.kind = .initialWall ∨ A.kind = .survivor then ends A.step
      else min (ends A.step) (ends (A.step+1))
    intactLeft := if e.kind = .initialWall then (T.height 0 - H).toNat else
      (q.map fun q => q.before.margin (T.fillingAt A.step) q.slot false).getD 0
    intactRight := if e.kind = .initialWall then (H - T.floor 0).toNat else
      (q.map fun q => q.before.margin (T.fillingAt A.step) q.slot true).getD 0
    workingSeparation := match q with
      | none => big.toNat + ⌈((e.regime.separation : ℝ) + e.regime.inset) * P⌉₊
      | some q => if q.run.trace.steps.length < helperOuterCut e r then 0 else
          (leastOn 0 (helperOuterCut e r) (fun u => q.run.trace.height u - q.run.trace.floor u) 0
            - 2 * recordBound e P).toNat
    center := t
    segmentEnd := W
    gridRadius := grid
    endpointStrip := 0 }

section Regular
variable (e : PassageCase) (r P : ℝ) (R : PassageRecord)

def movesSum (l : List (S20.RetainedMove S20.DiskPayload)) (a : Fin 2) : ℤ :=
  (l.map fun m => if (S08.forgetStep m.step).1 = (if a = 0 then .left else .right)
    then (S08.forgetStep m.step).2 else 0).sum

/-- Value on half `b` relative to the centre, `i` steps outward from the inner cut. -/
def cutValue (b : S21.Bit) (i : ℕ) : ℤ :=
  if b.forward then R.mainOffsets 1 b.coordinate + movesSum (R.after.moves.take i) b.coordinate
  else R.mainOffsets 0 b.coordinate -
    movesSum (R.before.moves.drop (R.before.moves.length - i)) b.coordinate

def cutLength (forward : Bool) : ℕ := outerCut e r forward - innerCut e r

/-- The strict regular set of pp.185--186: retained data only. -/
def RegularRecord : Prop :=
  R.before.first = -(outerCut e r false : ℤ) ∧ R.before.moves.length = cutLength e r false ∧
  R.after.first = innerCut e r ∧ R.after.moves.length = cutLength e r true ∧
  R.directIntervals = [] ∧ R.tags = e.tags ∧
  (∀ i a, |(R.mainOffsets i a : ℝ)| < (e.regime.v : ℝ)/1000 * P) ∧
  (∀ (b : S21.Bit), ∀ i ≤ cutLength e r b.forward, |(cutValue R b i : ℝ)| < (e.bound : ℝ) * P) ∧
  (∀ b : S21.Bit, e.kind = .none ∨ b ≠ e.half →
    ∃ i ≤ cutLength e r b.forward, (cutValue R b i : ℝ) < -10 * (e.regime.D : ℝ) * P) ∧
  (e.kind ≠ .none → ((e.regime.exterior : ℝ) + 2*e.regime.inset) * P <
    cutValue R e.half (cutLength e r e.half.forward)) ∧
  (if e.kind = .positive then ∃ x y, R.seam = some (x,y) ∧ ∀ g ∈ [x,y],
      g = seamChunk g.runs 0 (seamFar e P - seamNear e P + 1)
        (if g = x then -(seamFar e P : ℤ) else seamNear e P) ∧
      g.runs.length = seamFar e P - seamNear e P + 1 ∧
      ∀ i ≤ g.runs.length, |((g.runs.take i).sum : ℝ) - i| < (e.regime.v : ℝ)/1000 * P
    else R.seam = none) ∧
  (if e.hasHelper then ∃ B, R.helper = some B ∧ B.first = helperInner e r ∧
      B.moves.length = helperOuterCut e r - helperInner e r ∧
      (∀ a, |(R.helperOffsets a : ℝ) - seamNear e P| < (e.regime.v : ℝ)/200 * P) ∧
      ∀ a, (∀ i ≤ B.moves.length,
          |((R.helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ)| <
            (e.bound : ℝ) * P) ∧
        ∃ i ≤ B.moves.length,
          ((R.helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ) <
            -10 * (e.regime.D : ℝ) * P
    else R.helper = none ∧ R.helperOffsets = fun _ => 0)

end Regular

/-- One ordinary geometric run, of mass `2^{-(k+1)}` at `k`. -/
def geometricRun : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal ((1/2 : ℝ)^(k+1)) • Measure.dirac k

def chunkLaw (n : ℕ) (anchor : ℤ) : Measure S20.SeamChunk :=
  (Measure.pi fun _ : Fin n => geometricRun).map fun x => ⟨anchor,0,List.ofFn x,[],[],[],[]⟩

/-- Independent raw blocks with their fillings, six lattice offsets on a box of
size `P`, and ordinary runs, p.187. Offsets which are not used are zero. -/
def referenceFactors (e : PassageCase) (r P : ℝ) : S20.ReferenceFactors S20.DiskPayload where
  block := ![S20.blockLaw (S20.retainedMoveLaw plainMove) (-(outerCut e r false : ℤ)) (cutLength e r false),
    S20.blockLaw (S20.retainedMoveLaw plainMove) (innerCut e r) (cutLength e r true),
    S20.blockLaw (S20.retainedMoveLaw plainMove) (helperInner e r) (helperOuterCut e r - helperInner e r)]
  offset i := if i.val < 4 ∨ e.hasHelper = true then
      S20.uniformOn (Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)) else Measure.dirac 0
  seam := let n := seamFar e P - seamNear e P + 1
    if e.kind = .positive then
      ((chunkLaw n (-(seamFar e P : ℤ))).prod (chunkLaw n (seamNear e P))).map some
    else Measure.dirac none
  directIntervals := []
  tags := Measure.dirac e.tags
  hasHelper := e.hasHelper
  dummyMass := 0

def referenceRecord (e : PassageCase) (r P : ℝ) : Measure PassageRecord :=
  let f := referenceFactors e r P
  (((Measure.pi f.block).prod (Measure.pi f.offset)).prod (f.seam.prod f.tags)).map
    fun z => S20.assembleRecord f z.1.1 z.1.2 z.2.1 z.2.2

/-- The view of the actual lifted sample at base `a` and unit `r`. The label is
followed from the OUTER cut of the protected half, where the record prescribes a
large height; inside the retained block nothing is assumed about it. -/
def actualView {d : ℕ} (e : PassageCase) (r : ℝ) (a : Fin d)
    (x : HelperSample × (Fin d → ℤ)) : PassageView :=
  let T := x.1.trace
  let t := (x.2 a).toNat
  let cut := outerCut e r e.half.forward
  { trace := T
    base := t
    aperture := if e.kind = .none then ⟨.none,0⟩ else
      T.aperture (T.label t e.half.coordinate) (!e.half.forward)
        (if e.half.forward then t + cut else t - cut)
    charge := chargeAt x.1 x.2 cut a e.half.coordinate (!e.half.forward) e.prescription }

theorem passageRecord_tags (e : PassageCase) (r P : ℝ) (w : PassageView) :
    (passageRecord e r P w).tags = e.tags := rfl

theorem failedBuffers_fail (c : S20.RecordRegime) (hc : 0 ≤ c.exterior) (hi : 0 ≤ c.inset) (r P : ℝ) (hP : 0 < P)
    (h t i : Bool) : ¬ S20.Buffered c r P failedBuffers h t i := by
  intro hb
  have h4 := hb.2.2.2.2.1 0
  have hx : (0:ℝ) ≤ c.exterior := by exact_mod_cast hc
  have hy : (0:ℝ) ≤ c.inset := by exact_mod_cast hi
  simp only [failedBuffers, Int.cast_zero] at h4
  have : 0 ≤ ((c.exterior : ℝ) + if i = true then (c.inset : ℝ) else 0) * P := by
    apply mul_nonneg _ hP.le
    split <;> linarith
  linarith

end CriticalFK.I01
