import CriticalFK.I01DefsFan
import CriticalFK.I01DefsPrimaryLimit
import CriticalFK.S12DefsRetention
import CriticalFK.S12DefsMeasurable

/-! A countable, cost-free library of requests into the one finite fan.
Each request reads a caller, smooth time marks, an ordered large-jump rank,
or an interval of outer bases. It never supplies a second exploration.
The validity/coverage and affine-compiler statements are separate obligations. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- A cut of a time axis or of a ring word. `mark lo hi k` is the k-th neutral
uniform variable, moved to a rational band. `start` and `stop` are the two ends
of the axis, `beforeJump i` and `afterJump i` the exact steps next to the jump
designated by request number i. The last four are never hit by a generic mark,
and without them no ring and no polygon has a COMPLETE partition. -/
inductive MosaicTime where
  | mark (lo hi : ℚ) (k : ℕ)
  | start
  | stop
  | beforeJump (i : ℕ)
  | afterJump (i : ℕ)
  deriving Countable

inductive MosaicRequest where
  | fresh (address : S12.Address)
  | sweep (address : S12.Address) (t u : MosaicTime)
  | bridge (address : S12.Address) (cutoff : ℚ)
  | face (address : S12.Address) (cutoff : ℚ)
  | chunk (address : S12.Address) (cutoff : ℚ) (t u : MosaicTime)
  | central (t u : MosaicTime)
  | terminal (address : S12.Address) (t : MosaicTime)
  deriving Countable

instance : Encodable MosaicRequest := Encodable.ofCountable _

abbrev MosaicRequests := List MosaicRequest
abbrev MosaicMarks := Seeds × List ℕ

def mosaicRequests (h : ℕ) : MosaicRequests :=
  (Encodable.decode h).getD []

def MosaicRequest.address : MosaicRequest → S12.Address
  | .fresh a | .sweep a _ _ | .bridge a _ | .face a _ | .chunk a _ _ _ |
      .terminal a _ => a
  | .central _ _ => []

def MosaicRequest.isJump : MosaicRequest → Bool
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ => true
  | _ => false

/-- Position on [0,1]; the two jump cuts are steps and have no position. -/
def mosaicTime (marks : MosaicMarks) : MosaicTime → ℝ
  | .mark lo hi k => (lo:ℝ) + ((hi:ℝ)-(lo:ℝ)) * marks.1 (4, [], k)
  | .stop => 1
  | .start | .beforeJump _ | .afterJump _ => 0

def MosaicTime.Interior (marks : MosaicMarks) : MosaicTime → Prop
  | .mark lo hi k => 0 ≤ (lo:ℝ) ∧ lo < hi ∧ (lo:ℝ) < mosaicTime marks (.mark lo hi k) ∧
      mosaicTime marks (.mark lo hi k) < (hi:ℝ)
  | _ => True

def MosaicTime.isJumpCut : MosaicTime → Bool
  | .beforeJump _ | .afterJump _ => true
  | _ => false

def mosaicMarkLaw : Measure MosaicMarks := seedsLaw.prod Measure.count

/-- The cuts of a request. -/
def MosaicRequest.times : MosaicRequest → List MosaicTime
  | .sweep _ t u | .chunk _ _ t u | .central t u => [t,u]
  | .terminal _ t => [t]
  | _ => []

/-- The axis which a request cuts: the clock of its caller, one designated ring
(named by caller, cutoff and rank), or the central ring. -/
def markAxis (rank : ℕ) : MosaicRequest → ℕ × S12.Address × ℚ × ℕ
  | .sweep a _ _ | .terminal a _ => (0,a,0,0)
  | .chunk a ε _ _ => (1,a,ε,rank)
  | .central _ _ => (2,[],0,0)
  | _ => (3,[],0,0)

/-- One neutral mark cuts one axis, at one place: the paper's randomized cuts are independent. -/
def MarksSeparate (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  ∀ i j : ℕ, ∀ a b : MosaicRequest, q[i]? = some a → q[j]? = some b →
    ∀ (lo hi lo' hi' : ℚ) (k : ℕ),
      MosaicTime.mark lo hi k ∈ a.times → MosaicTime.mark lo' hi' k ∈ b.times →
      lo = lo' ∧ hi = hi' ∧ markAxis (m.2[i]?.getD 0) a = markAxis (m.2[j]?.getD 0) b

/-- Every ordered rank keeps its counting multiplicity. Non-jump positions
have rank zero; otherwise unused integers would give an infinite support mass.
A neutral mark is not used for two different cuts. -/
def marksHaveShape (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  m.2.length = q.length ∧ (∀ i : ℕ, ∀ a : MosaicRequest, q[i]? = some a →
    a.isJump = false → m.2[i]? = some 0) ∧ MarksSeparate q m

def requestTrace (x : PalmSample) (a : S12.Address) :
    List (PeelEvent (ST1.representative x.2.1.1.1)) :=
  ((finiteCaller x a).map (callerTrace x.2.1)).getD []

def requestState (x : PalmSample) (a : S12.Address) (j : ℕ) :
    Option (PeelState (ST1.representative x.2.1.1.1)) := do
  let c ← finiteCaller x a
  if j = 0 then
    some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
      (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩
  else ((callerTrace x.2.1 c)[j-1]?).map (·.after)

/-- Large events are selected in chronological order, before any attached
disk interior or passage-cost observation is inspected. -/
def jumpIndices (x : PalmSample) (a : S12.Address) (P : ℝ)
    (cutoff : ℚ) (face : Bool) : List ℕ :=
  (List.range (requestTrace x a).length).filter fun i : ℕ =>
    match (((requestTrace x a)[i]?).map (fun e => e.step) : Option F14.Step) with
    | some (.bridge _ j) => !face ∧ (cutoff:ℝ)*P < j
    | some (.face _ runs) => face ∧ (cutoff:ℝ)*P < max runs.length runs.sum
    | none => false

def requestJump (x : PalmSample) (a : S12.Address) (P : ℝ)
    (cutoff : ℚ) (face : Bool) (rank : ℕ) :
    Option (ℕ × PeelEvent (ST1.representative x.2.1.1.1)) := do
  let i ← (jumpIndices x a P cutoff face)[rank]?
  let e ← (requestTrace x a)[i]?
  some (i,e)

/-- Mosaic addresses use chronological jump selectors, not the perimeter ranks of
`finiteCaller`. Each child integer decodes `(face, cutoff, rank)`, with cutoff in
units of the central blue perimeter. Thus entering a child is a stopping rule and
does not inspect later jumps inside a retained survivor (P564, point 3b). -/
def descendMosaicCaller (x : PalmSample) :
    FanCaller (ST1.representative x.2.1.1.1) → S12.Address →
      Option (FanCaller (ST1.representative x.2.1.1.1))
  | c, [] => some c
  | c, i :: tail => do
      let (face, cutoff, rank) ← Encodable.decode (α := Bool × ℚ × ℕ) i
      if cutoff ≤ 0 then none else do
        let tr := callerTrace x.2.1 c
        let indices := (List.range tr.length).filter fun j =>
          match ((tr[j]?).map (·.step) : Option F14.Step) with
          | some (.bridge _ k) => !face ∧ (cutoff:ℝ) * palmBlue x < k
          | some (.face _ runs) => face ∧ (cutoff:ℝ) * palmBlue x < max runs.length runs.sum
          | none => false
        let j ← indices[rank]?
        let e ← tr[j]?
        descendMosaicCaller x (detachedCaller x.2.1 c e) tail

/-- Blue root `[]`, red root `[0]`; other initial labels are shifted by one,
as for the primary tree, but every descendant label is a chronological selector. -/
def mosaicCaller (x : PalmSample) (a : S12.Address) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let pair ← embeddedCut (markedLoop x)
  match a with
  | [] => some (freshCaller x.2.1 pair.1 true)
  | 0 :: tail => descendMosaicCaller x (freshCaller x.2.1 pair.2 true) tail
  | (i+1) :: tail => descendMosaicCaller x (freshCaller x.2.1 pair.1 true) (i :: tail)

def mosaicTrace (x : PalmSample) (a : S12.Address) :=
  ((mosaicCaller x a).map (callerTrace x.2.1)).getD []

def mosaicState (x : PalmSample) (a : S12.Address) (j : ℕ) :
    Option (PeelState (ST1.representative x.2.1.1.1)) := do
  let c ← mosaicCaller x a
  if j = 0 then some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩
  else ((callerTrace x.2.1 c)[j-1]?).map (·.after)

def mosaicJumpIndices (x : PalmSample) (a : S12.Address) (P : ℝ)
    (cutoff : ℚ) (face : Bool) : List ℕ :=
  (List.range (mosaicTrace x a).length).filter fun i =>
    match (((mosaicTrace x a)[i]?).map (·.step) : Option F14.Step) with
    | some (.bridge _ j) => !face ∧ (cutoff:ℝ)*P < j
    | some (.face _ runs) => face ∧ (cutoff:ℝ)*P < max runs.length runs.sum
    | none => false

def mosaicJump (x : PalmSample) (a : S12.Address) (P : ℝ)
    (cutoff : ℚ) (face : Bool) (rank : ℕ) :
    Option (ℕ × PeelEvent (ST1.representative x.2.1.1.1)) := do
  let i ← (mosaicJumpIndices x a P cutoff face)[rank]?
  let e ← (mosaicTrace x a)[i]?
  some (i,e)

/-- The step index of the jump designated by request i, if this request is a
jump of the same caller and its rank exists. -/
def designatedStep (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (a : S12.Address) (i : ℕ) : Option ℕ :=
  let rank := m.2[i]?.getD 0
  match q[i]? with
  | some (.bridge b ε) => if b = a then (mosaicJumpIndices x a P ε false)[rank]? else none
  | some (.face b ε) | some (.chunk b ε _ _) =>
      if b = a then (mosaicJumpIndices x a P ε true)[rank]? else none
  | _ => none

/-- The two sweeps next to a designated jump have free step counts; they end
and begin exactly at the jump (p.113). -/
def requestStep (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (a : S12.Address) : MosaicTime → ℕ
  | .start => 0
  | .stop => (mosaicTrace x a).length
  | .beforeJump i => (designatedStep x P q m a i).getD 0
  | .afterJump i => ((designatedStep x P q m a i).map (· + 1)).getD 0
  | t => ⌊F05.peelingTime P * mosaicTime m t⌋₊

/-- A legal time of a sweep or a stop of the caller a. -/
def ValidTime (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (a : S12.Address) (t : MosaicTime) : Prop :=
  t.Interior m ∧ t ≠ .stop ∧
  ∀ i, (t = .beforeJump i ∨ t = .afterJump i) → (designatedStep x P q m a i).isSome

/-- Full raw content of a requested piece. The frame and dart data are still
those of the original map. Geometry and projection rows are later readers. -/
structure MosaicPiece (x : PalmSample) where
  request : MosaicRequest
  first : ℕ
  last : ℕ
  before : Option (PeelState (ST1.representative x.2.1.1.1))
  after : Option (PeelState (ST1.representative x.2.1.1.1))
  events : List (PeelEvent (ST1.representative x.2.1.1.1))
  outerStart : ℕ
  outerStop : ℕ

def readMosaicPiece (x : PalmSample) (P : ℝ) (all : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (q : MosaicRequest) : MosaicPiece x :=
  let a := q.address
  let rank := m.2[i]?.getD 0
  let base : MosaicPiece x := ⟨q, 0, 0, mosaicState x a 0,
    mosaicState x a 0, [], 0, 0⟩
  match q with
  | .fresh _ => base
  | .sweep _ t u =>
      let l := requestStep x P all m a t
      let r := requestStep x P all m a u
      { base with
        first := l
        last := r
        before := mosaicState x a l
        after := mosaicState x a r
        events := ((mosaicTrace x a).drop l).take (r-l) }
  | .terminal _ t =>
      let l := requestStep x P all m a t
      { base with
        first := l
        last := l
        before := mosaicState x a l
        after := mosaicState x a l }
  | .bridge _ ε | .face _ ε | .chunk _ ε _ _ =>
      let face := match q with | .bridge _ _ => false | _ => true
      match mosaicJump x a P ε face rank with
      | none => { base with before := none, after := none }
      | some (j,e) =>
          let runs := match e.step with | .face _ v => v | _ => []
          let cuts := match q with
            | .chunk _ _ t u => (⌊(runs.length:ℝ)*mosaicTime m t⌋₊,
                ⌊(runs.length:ℝ)*mosaicTime m u⌋₊)
            | _ => (0,runs.length)
          { base with
            first := j
            last := j+1
            before := mosaicState x a j
            after := some e.after
            events := [e]
            outerStart := cuts.1
            outerStop := cuts.2 }
  | .central t u =>
      let p := palmBlue x
      { base with
        outerStart := ⌊(p:ℝ)*mosaicTime m t⌋₊
        outerStop := ⌊(p:ℝ)*mosaicTime m u⌋₊ }

def finiteMosaicPieces (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :=
  (mosaicRequests h).zipIdx.map fun (q,i) => readMosaicPiece x P (mosaicRequests h) m i q

def MosaicPiece.Valid {x : PalmSample} (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (p : MosaicPiece x) : Prop :=
  0 < P ∧ p.before.isSome ∧ p.after.isSome ∧
  match p.request with
  | .fresh a => ∃ c, mosaicCaller x a = some c ∧ c.fresh = true ∧
      0 < sourceSeed x.2.1.2 c.disk.key ∧ sourceSeed x.2.1.2 c.disk.key < 1 ∧
      ∃ r ∈ q, r.address = a ∧ r ≠ .fresh a ∧ r ≠ .terminal a .start ∧
        (∀ t u, r ≠ .central t u)
  | .sweep a t u => ValidTime x P q m a t ∧ ValidTime x P q m a u ∧
      p.first < p.last ∧ p.events.length = p.last-p.first
  | .bridge _ ε | .face _ ε => 0 < ε ∧ p.events.length = 1
  | .chunk _ ε t u => 0 < ε ∧ t.Interior m ∧ u.Interior m ∧
      t.isJumpCut = false ∧ u.isJumpCut = false ∧
      0 ≤ mosaicTime m t ∧ mosaicTime m u ≤ 1 ∧
      p.outerStart < p.outerStop ∧ p.events.length = 1 ∧
      ∃ e ∈ p.events, ∃ side runs, e.step = .face side runs ∧ p.outerStop ≤ runs.length
  | .central t u => t.Interior m ∧ u.Interior m ∧
      t.isJumpCut = false ∧ u.isJumpCut = false ∧
      0 ≤ mosaicTime m t ∧ mosaicTime m u ≤ 1 ∧
      p.outerStart < p.outerStop ∧ p.outerStop ≤ palmBlue x
  -- A marked stop rounded to zero still contains the untouched fresh source.
  -- Only the explicit `.start` request may retain that disk without exploration.
  | .terminal a t => ValidTime x P q m a t ∧ (t ≠ .start → 0 < p.first)

/-- No operation is done twice: two chunks of one ring have disjoint slices,
two operations of one caller have disjoint step intervals, and nothing of the
caller comes after a stop. A sweep next to a designated jump excludes it. -/
def MosaicPiece.Separate {x : PalmSample} (p q : MosaicPiece x) : Prop :=
  match p.request, q.request with
  | .fresh _, _ | _, .fresh _ => True
  | .central _ _, .central _ _ => p.outerStop ≤ q.outerStart ∨ q.outerStop ≤ p.outerStart
  | .central _ _, _ | _, .central _ _ => True
  | .terminal a _, .terminal b _ => a ≠ b
  | .terminal a _, r => r.address = a → q.last ≤ p.first
  | r, .terminal a _ => r.address = a → p.last ≤ q.first
  | r, r' => r.address = r'.address → p.last ≤ q.first ∨ q.last ≤ p.first ∨
      (r.isJump = true ∧ r'.isJump = true ∧ p.first = q.first ∧
        (p.outerStop ≤ q.outerStart ∨ q.outerStop ≤ p.outerStart))

/-- The complete raw filling is retained at every executed step. -/
def MosaicPiece.decorations {x : PalmSample} (p : MosaicPiece x) :
    List (F14.Step × S08.Filling) := p.events.map fun e => (e.step,e.child.filling)

/-- The same embedded disk with boundary slot i as its root. -/
def EmbeddedDisk.rerootAt {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (i : ℕ) :
    EmbeddedDisk M :=
  if h : ∃ (E : S03.Disk D.filling.1) (e : S03.DiskDart E ≃ S03.DiskDart D.filling.2),
      ∃ r, S03.boundaryDart D.filling.2 i = some r ∧
      (∀ a, e (S03.diskFlip E a) = S03.diskFlip D.filling.2 (e a)) ∧
      (∀ a, e (S03.diskNext E a) = S03.diskNext D.filling.2 (e a)) ∧
      (∀ a, S03.diskCrossed E a ↔ S03.diskCrossed D.filling.2 (e a)) ∧
      ∀ j < D.filling.1, (S03.boundaryDart E j).map e = some ((S03.diskNext D.filling.2)^[j] r)
  then ⟨⟨D.filling.1,h.choose⟩, D.dart ∘ h.choose_spec.choose, D.anchor, D.blue⟩ else D

/-- The survivor of a peeling, rooted at its active slot. After a right positive
jump of degree k the old root is k-2 slots away from it, so without this change
the start of the continuation would be missing in the payload (L7.15). -/
def PeelState.pointedDisk {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) : EmbeddedDisk M :=
  z.disk.rerootAt (z.disk.boundary.idxOf z.frame.active)

/-- The disk of a terminal. A caller which starts here afresh keeps its own root;
every other disk is rooted at the active slot. -/
def MosaicPiece.terminalCell {x : PalmSample} (p : MosaicPiece x) :
    Option (EmbeddedDisk (ST1.representative x.2.1.1.1)) :=
  p.after.map fun z => if p.last = 0 ∧
    ((mosaicCaller x p.request.address).map (·.fresh)).getD false = true
  then z.disk else z.pointedDisk

def MosaicPiece.terminalDisk {x : PalmSample} (p : MosaicPiece x) : Option S08.Filling :=
  p.terminalCell.map (·.filling)

def MosaicPiece.sideChange {x : PalmSample} (p : MosaicPiece x) : ℤ × ℤ :=
  let before := p.before.map (·.frame.lengths) |>.getD ⟨0,0⟩
  let after := p.after.map (·.frame.lengths) |>.getD ⟨0,0⟩
  ((after.left:ℤ)-before.left, (after.right:ℤ)-before.right)

/-- Original physical occurrences identify duplicated prefixes. A later
normal form must do each shared operation once; it cannot resample its child. -/
def MosaicPiece.eventKeys {x : PalmSample} (p : MosaicPiece x) : List ℕ :=
  (List.range p.events.length).map fun i =>
    ((mosaicState x p.request.address (p.first+i)).map (·.frame.active)).getD 0

theorem freshPiece_no_events (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (a : S12.Address) :
    (readMosaicPiece x P q m i (.fresh a)).events = [] := rfl

theorem mosaicDecorations_length {x : PalmSample} (p : MosaicPiece x) :
    p.decorations.length = p.events.length := by simp [MosaicPiece.decorations]

end CriticalFK.I01
