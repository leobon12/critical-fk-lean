import CriticalFK.S48DefsSphere
import CriticalFK.S48DefsLevel
import CriticalFK.I01DefsPrimaryExtraction

/-! S48: the fan of Section 7 (`I01.finiteCaller`) and its limit. The limit is read from the tree space `T`: at every
address `a` there is a sample of `T` (disk, one exploration, its pieces). The fan has another law than the tree of
`T.shift`: a negative child keeps the targets of its ancestor, so its target is uniform on the part of its boundary which is
left of the ORIGINAL rim; a fresh birth gets a new source; children are ordered by perimeter. One step of the fan is one step
of `T` CONDITIONED on the target; that is the whole comparison of the two trees. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

/-- The same disk, rooted at the label `u`. -/
def turn (u : ℝ) (y : LoopDisk) : LoopDisk := ((y.1.1, y.label u), y.2)

/-- The number (in `S07.jumpEnumeration`) of the jump with exactly `i` larger ones; 0 if there is none. -/
def bySize (v : S07.CornerPath) (i : ℕ) : ℕ :=
  if h : ∃ n, (S07.jumpEnumeration v n).isSome ∧ {m | S07.jumpSize v n < S07.jumpSize v m}.Finite ∧
    {m | S07.jumpSize v n < S07.jumpSize v m}.ncard = i then h.choose else 0

/-- What is left of an original rim on the boundary of a disk. `birth`: the address where the rim and its private list
of targets were born; the positions `(lo, hi)` of that rim (from its source, counterclockwise, total length 1) are still
eligible; the position `p` there is the position `(p - origin) * rate` of the disk, from its own source. -/
structure Rim where
  birth : List ℕ
  lo : ℝ
  hi : ℝ
  origin : ℝ
  rate : ℝ

def Rim.whole (a : List ℕ) : Rim := ⟨a, 0, 1, 0, 1⟩
def Rim.own (R : Rim) (p : ℝ) : ℝ := (p - R.origin) * R.rate
def Rim.back (R : Rim) (q : ℝ) : ℝ := q / R.rate + R.origin

/-- Lowest height of a side before the time `t`: below it the slots are old. -/
def lowest (v : S07.CornerPath) (a : S07.Side) (t : ℝ≥0) : ℝ := sInf (S07.sidePath v a '' {s | s < t})

/-- The rim of the disk cut off by a negative jump at `(t, a)`. Heights count from the target; the left side is
the arc from the source counterclockwise to the target, so the height `h` is the position `l - h` on the left and `l + h` on the right.
If nothing of the old rim is left, the child `b` is a fresh birth. -/
def Rim.pass (R : Rim) (v : S07.CornerPath) (t : ℝ≥0) (a : S07.Side) (b : List ℕ) : Rim :=
  let l := S07.sidePath v .left 0
  let w : ℝ × ℝ × ℝ := match a with
    | .left => (l - lowest v .left t, l - S07.sidePath v .left t, l - S07.sideLeft v .left t)
    | .right => (l + S07.sidePath v .right t, l + lowest v .right t, l + S07.sidePath v .right t)
  let lo := max R.lo (R.back w.1)
  let hi := min R.hi (R.back w.2.1)
  if lo < hi then ⟨R.birth, lo, hi, R.back w.2.2, R.rate / |S07.sideJump v a t|⟩ else Rim.whole b

/-- The rim of the child number `i` (in the order of the sizes), with address `b`. -/
def Rim.child (R : Rim) (v : S07.CornerPath) (i : ℕ) (b : List ℕ) : Rim :=
  match S07.jumpEnumeration v (bySize v i) with
  | none => Rim.whole b
  | some j => if 0 < S07.sideJump v j.2 j.1 then Rim.whole b else R.pass v j.1 j.2 b

def rimFrom (v : List ℕ → S07.CornerPath) : List ℕ → Rim → List ℕ → Rim
  | _, R, [] => R
  | b, R, i :: a => rimFrom v (b ++ [i]) (R.child (v b) i (b ++ [i])) a

/-- `u` is the first entry of the list which is still eligible (`I01.FanCaller.target`). -/
def Rim.First (R : Rim) (m : ℕ → ℝ) (u : ℝ) : Prop :=
  ∃ j, m j = u ∧ u ∈ Ioo R.lo R.hi ∧ ∀ i < j, m i ∉ Ioo R.lo R.hi

variable {Ω : Type} [MeasurableSpace Ω]

/-- The conditional law of the sample given disk and target. -/
def IsRedraw (T : TreeSpace Ω) (κ : ProbabilityTheory.Kernel (LoopDisk × ℝ) Ω) : Prop :=
  ProbabilityTheory.IsMarkovKernel κ ∧
    T.law.map (fun ω => (ask T ω, ω)) = (T.law.map (ask T)).compProd κ

/-- A limit fan: a sample of `T` at every address, and at every address uniform numbers: number 0 is the source, number
`j+1` the target `j` of the list which is born there. `start = none` is a birth (own source, whole rim); `some (lo, hi)` starts at the
pinch with an OLD rim, of which the positions between `lo` and `hi` are eligible: this is what a negative child is. Data only. -/
structure FanSpace (T : TreeSpace Ω) (Z : Type) [MeasurableSpace Z] where
  law : Measure Z
  node : Z → List ℕ → Ω
  marks : Z → List ℕ → ℕ → ℝ
  start : Option (ℝ × ℝ)

variable {T : TreeSpace Ω} {Z : Type} [MeasurableSpace Z]

def startRim : Option (ℝ × ℝ) → Rim
  | none => Rim.whole []
  | some w => ⟨[], w.1, w.2, 0, 1⟩

def FanSpace.path (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : S07.CornerPath := T.path (Φ.node z a)
/-- The rim at an address; it reads the paths at the strict ancestors only. -/
def FanSpace.rim (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : Rim := rimFrom (Φ.path z) [] (startRim Φ.start) a
/-- A birth with its own source and list (`I01.PrimaryLimit.fresh`). -/
def FanSpace.Fresh (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : Prop :=
  (Φ.rim z a).birth = a ∧ (a = [] → Φ.start = none)
/-- The disk at an address, rooted at its pinch (the root of the finite disk; the source sits at the label `marks a 0`). -/
def FanSpace.rooted (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : LoopDisk :=
  if Φ.Fresh z a then turn (-Φ.marks z a 0) (T.disk (Φ.node z a)) else T.disk (Φ.node z a)

/-- Relative length and chart of the cell at an address, in the root. -/
def FanSpace.sizeFrom (Φ : FanSpace T Z) (z : Z) : List ℕ → List ℕ → ℝ
  | _, [] => 1
  | b, i :: a => S07.jumpSize (Φ.path z b) (bySize (Φ.path z b) i) * Φ.sizeFrom z (b ++ [i]) a
def FanSpace.viewFrom (Φ : FanSpace T Z) (z : Z) : List ℕ → List ℕ → ℂ → ℂ
  | _, [] => id
  | b, i :: a => T.map (Φ.node z b) (bySize (Φ.path z b) i) ∘ Φ.viewFrom z (b ++ [i]) a
abbrev FanSpace.size (Φ : FanSpace T Z) (z : Z) : List ℕ → ℝ := Φ.sizeFrom z []
abbrev FanSpace.view (Φ : FanSpace T Z) (z : Z) : List ℕ → ℂ → ℂ := Φ.viewFrom z []

/-- A birth at the root, and the disks of the positive jumps. -/
def FanSpace.positive (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : Bool :=
  match a.getLast? with
  | none => Φ.start.isNone
  | some i => decide (S07.positiveJump (Φ.path z a.dropLast) (bySize (Φ.path z a.dropLast) i))

/-- Direction bit of a cell below the root: the ring was found on the right side (`I01.callerDirection`). -/
def FanSpace.rightward (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : Bool :=
  match a.getLast? with
  | none => false
  | some i => match S07.jumpEnumeration (Φ.path z a.dropLast) (bySize (Φ.path z a.dropLast) i) with
    | none => false
    | some j => decide (0 < S07.sideJump (Φ.path z a.dropLast) j.2 j.1 ∧ j.2 = .right)

/-- The piece of the parent at `a ++ [i]`, with its new source at a fresh birth. -/
def FanSpace.given (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (i : ℕ) : LoopDisk :=
  let y := T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))
  if Φ.Fresh z (a ++ [i]) then turn (Φ.marks z (a ++ [i]) 0) y else y

/-- **The law of the limit fan** (text of H09). The root disk is independent of ALL numbers, the numbers are uniform and independent; the disk of
a child is the piece of the parent, with a new source at a fresh birth; the target at a node is the first eligible entry of its list; given all
numbers, the root disk and all nodes at depth `< d`, the nodes at depth `d` are independent, each drawn by the conditional law of `T` given
its disk and its target. -/
def IsFan (Φ : FanSpace T Z) : Prop :=
  IsDiskTree T ∧ TargetFree T ∧ (∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) ∧
  IsProbabilityMeasure Φ.law ∧ (∀ a, Measurable fun z => Φ.node z a) ∧ Measurable Φ.marks ∧
  Φ.law.map (fun z => (T.disk (Φ.node z []), Φ.marks z)) =
    unitLaw.prod (Measure.infinitePi fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw) ∧
  (∀ᵐ z ∂Φ.law, ∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i) ∧
  (∀ᵐ z ∂Φ.law, ∀ a, ∃ u, (Φ.rim z a).First (fun j => Φ.marks z (Φ.rim z a).birth (j + 1)) u ∧
    S07.sidePath (Φ.path z a) .left 0 = (Φ.rim z a).own u) ∧
  ∃ κ : ProbabilityTheory.Kernel (LoopDisk × ℝ) Ω, IsRedraw T κ ∧
    ∀ (d : ℕ) (S : Finset (List ℕ))
      (A : Set (({a : List ℕ // a.length < d} → Ω) × LoopDisk × (List ℕ → ℕ → ℝ))) (B : List ℕ → Set Ω),
      (∀ a ∈ S, a.length = d) → MeasurableSet A → (∀ a, MeasurableSet (B a)) →
      let past := fun z => ((fun a => Φ.node z a.1 : {a : List ℕ // a.length < d} → Ω), T.disk (Φ.node z []), Φ.marks z)
      Φ.law (past ⁻¹' A ∩ {z | ∀ a ∈ S, Φ.node z a ∈ B a}) =
        ∫⁻ z in past ⁻¹' A, ∏ a ∈ S, κ (ask T (Φ.node z a)) (B a) ∂Φ.law

/-- The cells of generation `d` of the fan. -/
def FanSpace.cells (Φ : FanSpace T Z) (d : ℕ) (z : Z) : Set (Set ℂ) :=
  {K | ∃ a : List ℕ, a.length = d ∧ K = Φ.view z a '' Metric.closedBall 0 1}

/-! The finite fan of ONE disk is the fan of I01 on the capped disk. -/

/-- A disk with the seeds of I01. -/
abbrev FanInput := S08.Filling × I01.Seeds

def fanLaw (k : ℕ) : Measure FanInput :=
  ((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)).prod I01.seedsLaw

abbrev seeded {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) : I01.FiniteSample J.index := (J.sample, u)

def capFan {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) (a : List ℕ) :
    Option (I01.FanCaller (ST1.representative J.sample.1)) :=
  I01.descendCaller (seeded J u) (I01.freshCaller (seeded J u) J.interior true) a

/-- `none`: a birth. `some (i, j)`: the caller starts at slot 0 and only the slots `i ≤ · < j` are eligible. -/
def startCaller {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) :
    Option (ℕ × ℕ) → I01.FanCaller (ST1.representative J.sample.1)
  | none => I01.freshCaller (seeded J u) J.interior true
  | some w => ⟨J.interior, J.interior.key, J.interior.boundary, (J.interior.boundary.take w.2).drop w.1, 0, false, false⟩

def fanFrom {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) (w : Option (ℕ × ℕ)) (a : List ℕ) :
    Option (I01.FanCaller (ST1.representative J.sample.1)) :=
  I01.descendCaller (seeded J u) (startCaller J u w) a

example {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) (a : List ℕ) : fanFrom J u none a = capFan J u a := rfl

def callerSteps {k : ℕ} (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1)) : List F14.Step :=
  (I01.callerTrace x c).map (·.step)
def callerSplit {k : ℕ} (x : I01.FiniteSample k) (c : I01.FanCaller (ST1.representative x.1.1)) : S08.SideLengths :=
  (I01.frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x).getD c.active))).lengths

/-- `PathNear` with one more clause for the SAME change of time (behind it the side sum of the finite path stays small), and near lifetimes. -/
def PathNearLate (ε : ℝ) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (v : S07.CornerPath) : Prop :=
  (∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ S07.perimeter v h < ε ∧
    ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧
      dist (S08.vectorEval (S08.sequencePath k b (asSequence w)) (l t)) (v.2.val t) < ε) ∧
      ∀ (i : ℕ) c, (l h : ℝ) * F05.peelingTime k ≤ i → S08.runLengths b (w.take i) = some c → (c.perimeter : ℝ) < ε * k) ∧
  |(w.length : ℝ) / F05.peelingTime k - v.1.toReal| < ε

theorem PathNearLate.near {ε : ℝ} {k : ℕ} {b w v} (h : PathNearLate ε k b w v) : PathNear ε k b w v := by
  obtain ⟨⟨t, h1, h2, h3, l, h4, -⟩, -⟩ := h
  exact ⟨t, h1, h2, h3, l, h4⟩

/-- Position (on the rim of its birth) of the entry `j` of the list which is read at `a`. -/
def entryAt (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) : ℝ := Φ.marks z (Φ.rim z a).birth (j + 1)

/-- The same entry as a fraction of the rim of the disk at `a`, counted from the root of the finite disk. -/
def placeAt (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) : ℝ :=
  if Φ.Fresh z a then Int.fract (entryAt Φ z a j + Φ.marks z a 0) else (Φ.rim z a).own (entryAt Φ z a j)

/-- The entry `j` sits on the rim of the finite disk exactly if its position is still eligible, and then at nearly the same place.
Entries outside of the start window (only if the fan starts with a window) are not compared. -/
def EntryNear (Φ : FanSpace T Z) (ε : ℝ) {k : ℕ} (x : I01.FiniteSample k)
    (c : I01.FanCaller (ST1.representative x.1.1)) (z : Z) (a : List ℕ) (j : ℕ) : Prop :=
  ((Φ.rim z a).birth = [] → entryAt Φ z a j ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi) →
  ∃ t, c.targetAt x j = some t ∧
    if entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi then
      t ∈ c.disk.boundary ∧ |(c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 - placeAt Φ z a j| < ε
    else t ∉ c.disk.boundary

/-- **A finite caller is near the limit node at `a`.** `P` and `unit` are the units of length and area, `r` the length of the root in the
unit `P`; `place` puts the finite sphere onto the sphere, `emb` the disc of the limit root. In this order: length, area, the WHOLE
cell, type of the birth, direction of the ring, source number (also of a non-fresh birth, where it is not used), target list, places of
the entries of the list on the rim of the disk, path up to its end with its lifetime. -/
def CallerNear (Φ : FanSpace T Z) (ε P unit r : ℝ) {k : ℕ} (x : I01.FiniteSample k)
    (place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) (emb : ℂ → ST3.Sphere)
    (c : I01.FanCaller (ST1.representative x.1.1)) (z : Z) (a : List ℕ) (withPath : Prop) : Prop :=
  |(c.disk.filling.1 : ℝ) / P - r * Φ.size z a| < ε ∧
  |unit * S03.diskVolume c.disk.filling.2 - (r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε ∧
  (∀ p ∈ c.disk.cell, ∃ w ∈ Metric.closedBall (0 : ℂ) 1, dist (place p) (emb (Φ.view z a w)) < ε) ∧
  c.fresh = decide (Φ.Fresh z a) ∧ c.positive = Φ.positive z a ∧
  (a ≠ [] → I01.callerDirection x c = Φ.rightward z a) ∧
  |I01.sourceSeed x.2 c.disk.key - Φ.marks z a 0| < ε ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε → |I01.targetSeed x.2 c.poolKey j - Φ.marks z (Φ.rim z a).birth (j + 1)| < ε) ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε → EntryNear Φ ε x c z a j) ∧
  (withPath → PathNearLate ε c.disk.filling.1 (callerSplit x c) (callerSteps x c) (Φ.path z a))

/-- All callers at depth `≤ d` with small labels are near, in the chart of the frame. `w` is the finite start window. -/
def CallersNear (Φ : FanSpace T Z) (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (x : FanInput) (F : Frame x.1) (z : Z) : Prop :=
  ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, (i : ℝ) < 1 / ε) → ∃ c, fanFrom F.cap x.2 w a = some c ∧
    CallerNear Φ ε x.1.1 (areaUnit x.1.1) 1 (seeded F.cap x.2) F.place OnePoint.some c z a (a.length < d)

/-- Nearness to depth `d`; unresolved are the cells of generation `d` of the fan (compare `Near`). The cap is the chosen one,
because the numbers of its flags are the keys of the seeds. -/
def FanNear (Φ : FanSpace T Z) (w : Option (ℕ × ℕ)) (d : ℕ) (ε : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∃ F : Frame x.1, I01.joinedDisk x.1.2 = some F.cap ∧ SpatialNear ε (Φ.cells d z) F (Φ.rooted z []) ∧ CallersNear Φ w d ε x F z

/-- The same for a birth, with everything resolved (compare `FullNear`). -/
def FanFull (Φ : FanSpace T Z) (d : ℕ) (ε : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∃ F : Frame x.1, I01.joinedDisk x.1.2 = some F.cap ∧ SpatialNear ε ∅ F (Φ.rooted z []) ∧ AreaNear ε ∅ F (Φ.rooted z []) ∧
    CallersNear Φ none d ε x F z

/-- The finite window is within `δ` of the start window of the limit. -/
def Fits (Φ : FanSpace T Z) (δ : ℝ) (k : ℕ) : Option (ℕ × ℕ) → Prop
  | none => Φ.start = none
  | some w => w.1 < w.2 ∧ w.2 ≤ k ∧ ∃ p, Φ.start = some p ∧ |(w.1 : ℝ) / k - p.1| < δ ∧ |(w.2 : ℝ) / k - p.2| < δ

/-- The claim at depth `d`, locally uniform in the window. -/
def FanCoupled (Φ : FanSpace T Z) (d : ℕ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ w, Fits Φ δ k w → P191.CoupledUpTo ε (fanLaw k) Φ.law (FanNear Φ w d ε)

/-- The claim for ALL windows: this is the induction hypothesis which T6 needs. -/
def AllCoupled (T : TreeSpace Ω) (d : ℕ) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (Φ : FanSpace T Z), IsFan Φ → FanCoupled Φ d

/-! The freely mixed pair (`I01.pairLaw`). -/

/-- Addresses of the two sides in the common tree of I01: the blue disk is the root, the red disk has the address `[0]`. -/
def sideAddress : Bool → List ℕ → List ℕ
  | false, [] => []
  | false, i :: a => (i + 1) :: a
  | true, a => 0 :: a

/-- The sign of the central loop. -/
def fairBit : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- The code of the mixed pair: perimeters with the smooth weight, uniform ring word, two free critical disks. -/
def mixedCode (P : ℝ) : Measure P191.CutCode :=
  S09.normalizedFinite (Measure.sum fun p : ℕ × ℕ => if 0 < p.1 ∧ S03.centralWindow p.1 p.2 then
    ENNReal.ofReal (I01.perimeterDensity P p.1 * S03.ringKernel p.1 p.2) •
      (S03.ringFillings p.1 p.2).map (Sigma.mk p) else 0)

/-- The limit of `perimeterDensity`: common length `s` with density proportional to `exp(-s-1/s)`. -/
def mixedLength : Measure ℝ :=
  S09.normalizedFinite (volume.withDensity fun s => if 0 < s then ENNReal.ofReal (Real.exp (-s - 1 / s)) else 0)

/-- Common length and two independent fans; side `false` is blue. -/
def pairFanLaw (Φ : FanSpace T Z) : Measure (ℝ × (Bool → Z)) := mixedLength.prod (Measure.pi fun _ : Bool => Φ.law)

/-- The two disks are glued to a sphere along their boundaries by length. The roots are the two disks at the start of the ring, so
the labels `t` and `-t` meet (a uniform phase is already contained in the uniform roots). -/
def Welded (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) : Prop :=
  Function.Injective (e false) ∧ Function.Injective (e true) ∧ range (e false) ∪ range (e true) = univ ∧
  range (e false) ∩ range (e true) = S08.closureExtension (e false) '' Metric.sphere (0 : ℂ) 1 ∧
  ∀ t : ℝ, S08.closureExtension (e false) ((Φ.rooted (q.2 false) []).label t) =
    S08.closureExtension (e true) ((Φ.rooted (q.2 true) []).label (-t))

example : (Rim.whole []).own (1 / 2) = 1 / 2 ∧ startRim none = startRim (some (0, 1)) := by
  constructor <;> simp [startRim, Rim.whole, Rim.own]

end CriticalFK.S48
