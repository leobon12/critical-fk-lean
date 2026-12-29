import CriticalFK.P1488Carry

/-! P1488, objects of the plan for `H19.GapHelped`. A `Stage` is ONE sample with its helper: the main exploration
in the disk, the aperture step, the starting polygon of the helper inside the disk in use, the helper run. The
ordinary sample and every completion are stages (gaps 2 and 3). The retained flags have NAMES which depend on the
record only (`Name`, `Named`); two stages with one record are compared name by name (gaps 4 and 5). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1488
open I01 S03 ST1 P506 P579 P1492

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- Slot `k` (cyclic, any integer) of an embedded disk as a side of the map. -/
def slotAt (T : EmbeddedDisk M) (k : ℤ) : Option (TutteSide M) :=
  (boundaryDart T.filling.2 (k % (T.filling.1 : ℤ)).toNat).map T.dart

structure Stage (M : ST1.Decorated n) where
  disk : EmbeddedDisk M
  trace : SegmentTrace
  base : ℕ
  /-- The step of the aperture; its child is the disk in use (the last polygon if there is no such step). -/
  step : ℕ
  /-- The slot of the label in the disk in use. -/
  slot : ℕ
  /-- The starting polygon of the helper, read from its first slot. -/
  poly : EmbeddedDisk M
  run : SegmentTrace
  /-- Place of the slot of the label in `poly`: its signed distance from the first slot. -/
  offset : ℤ

namespace Stage
variable (W : Stage M) (e : PassageCase) (r P : ℝ)

def main : DrawnTrace M := drawTrace W.trace W.disk
def inner : DrawnTrace M := drawTrace W.run W.poly
def used : EmbeddedDisk M := W.main.child W.step
def label : ℤ := W.trace.label W.base e.half.coordinate
def gapSteps : Set ℕ := Ico (W.base - innerCut e r) (W.base + innerCut e r)
def farSteps : Set ℕ := {u | (u < W.base - outerCut e r false ∨
  (W.base + outerCut e r true ≤ u ∧ u < W.trace.steps.length)) ∧ u ≠ W.step}

/-- The near pieces of `I01.passagePieces` with a helper, written for a stage. On the disk in use the arc has
radius `2 v P`: the inner corners of the omitted middle of the ring lie
at inner distance up to `(1 + 1/5 + 1/10 + 1/200) v P` from the label, and all these triangles must be near. -/
def near : Set (FlagSphere M.1.val) :=
  let G := W.main; let I := W.inner; let v : ℝ := (e.regime.v : ℝ)*P
  (G.trunk (W.gapSteps e r) ∪ G.born (W.gapSteps e r)) ∪
  (G.frontier (W.base - innerCut e r) (G.tipBand W.base (2*v)) ∪
    G.frontier (W.base + innerCut e r) (G.tipBand W.base (2*v))) ∪
  (W.used.arc W.slot {k | (k : ℝ) ≤ 2*v} ∪ if e.kind = .positive then
    G.frontier (W.step+1) {L | |((L - W.label e : ℤ) : ℝ)| ≤ v} else ∅) ∪
  (I.trunk (Iio (helperInner e r)) ∪ I.born (Iio (helperInner e r))) ∪
  (I.frontier 0 (I.tipBand 0 (2*v)) ∪ I.frontier (helperInner e r) (I.tipBand 0 (2*v)))

/-- The far pieces with a helper; on the disk in use the arc outside the radius `(D - v) P`, so that every slot which is not far is intact in every completion. -/
def far : Set (FlagSphere M.1.val) :=
  let G := W.main; let I := W.inner; let R : ℝ := (e.regime.D : ℝ)*P
  let tail := Ico (helperOuterCut e r) W.run.steps.length
  (G.trunk (W.farSteps e r) ∪ G.born (W.farSteps e r) ∪
    if W.step = W.trace.steps.length then ∅ else G.last.cell) ∪
  ((G.state W.step).slotTrace 0 ∪ (G.state (W.step+1)).slotTrace 0) ∪
  (W.used.arc W.slot {k | ((e.regime.D : ℝ) - (e.regime.v : ℝ))*P ≤ (k : ℝ)} ∪ if e.kind = .positive then
    G.frontier (W.step+1) {L | R ≤ |((L - W.label e : ℤ) : ℝ)|} else ∅) ∪
  (I.trunk tail ∪ I.born tail ∪ I.last.cell) ∪ closure W.disk.cellᶜ

/-- The geometry and all buffers, without the inset. -/
structure Ok : Prop where
  geo : DiskGeometry W.disk
  runs : Runs W.disk.filling W.trace.steps W.trace.survivor
  perimeter : W.trace.perimeter = W.disk.filling.1
  cuts : outerCut e r false < W.base ∧ W.base + outerCut e r true < W.trace.steps.length
  kind : e.kind = .positive ∨ e.kind = .negative
  past : e.kind = .positive → W.step + 1 ≤ W.base - outerCut e r false ∧ ¬ W.trace.Inside (W.label e) W.step ∧
    ∀ u, W.step < u → u ≤ W.base - outerCut e r false → W.trace.Inside (W.label e) u
  future : e.kind = .negative → W.base + outerCut e r true ≤ W.step ∧ W.step ≤ W.trace.steps.length ∧
    (∀ u, W.base + outerCut e r true ≤ u → u ≤ W.step → W.trace.Inside (W.label e) u) ∧
    (W.step < W.trace.steps.length → ¬ W.trace.Inside (W.label e) (W.step + 1))
  slot : W.trace.apertureSlot W.step (W.label e) = some W.slot
  clear : ∀ u, (e.kind = .positive → W.step < u ∧ u ≤ W.base - outerCut e r false) →
    (e.kind = .negative → W.base + outerCut e r true ≤ u ∧ u ≤ W.step) →
    (e.regime.exterior : ℝ)*P < ((W.trace.height u - W.label e : ℤ) : ℝ) ∧
    (e.regime.exterior : ℝ)*P < ((W.label e - W.trace.floor u : ℤ) : ℝ)
  ends : ∀ u, u = W.step ∨ u = W.step + 1 → u ≤ W.trace.steps.length →
    (e.regime.exterior : ℝ)*P < |((W.label e - W.trace.height u : ℤ) : ℝ)| ∧
    (e.regime.exterior : ℝ)*P < |((W.label e - W.trace.floor u : ℤ) : ℝ)|
  width : ∀ u, W.base - outerCut e r false ≤ u → u ≤ W.base + outerCut e r true →
    (e.regime.exterior : ℝ)*P + 2*(recordBound e P : ℝ) < ((W.trace.height u - W.trace.floor u : ℤ) : ℝ)
  central : ∀ (j : ℤ) (a : Fin 2), |j| ≤ innerCut e r →
    |((W.trace.path (W.base + j) a - W.trace.path W.base a : ℤ) : ℝ)| < (e.regime.v : ℝ)/5*P
  polyGeo : DiskGeometry W.poly
  polyFlags : W.poly.flags ⊆ W.used.flags
  polyCell : W.poly.cell ⊆ W.used.cell
  polyBlue : W.poly.blue = W.used.blue
  polyRuns : Runs W.poly.filling W.run.steps W.run.survivor
  polyPerimeter : W.run.perimeter = W.poly.filling.1
  long : helperOuterCut e r ≤ W.run.steps.length
  polyWidth : ∀ u ≤ helperOuterCut e r,
    (e.regime.separation : ℝ)*P + 2*(recordBound e P : ℝ) < ((W.run.height u - W.run.floor u : ℤ) : ℝ)
  polyCentral : ∀ (j : ℕ) (a : Fin 2), j ≤ helperInner e r → |(W.run.path j a : ℝ)| < (e.regime.v : ℝ)/5*P
  offset : |(W.offset : ℝ)| < (e.regime.v : ℝ)/10*P
  /-- Up to distance `D P` from the label the slots of the disk in use are slots of the polygon, in order. -/
  arc : ∀ k : ℤ, |(k : ℝ)| ≤ (e.regime.D : ℝ)*P → slotAt W.poly (W.offset + k) = slotAt W.used (W.slot + k)

/-- The helper starts in the whole disk in use: the ordinary sample. -/
def Whole : Prop := W.poly.flags = W.used.flags ∧ W.poly.cell = W.used.cell ∧
  ∀ k : ℤ, slotAt W.poly (W.offset + k) = slotAt W.used (W.slot + k)

/-- The record is the one of the stage. The anchors are read as in `Charge.anchorDistance`. -/
structure Reads (R : PassageRecord) : Prop where
  before : R.before = W.trace.block (W.base - outerCut e r false) (outerCut e r false - innerCut e r)
    (-(outerCut e r false : ℤ))
  after : R.after = W.trace.block (W.base + innerCut e r) (outerCut e r true - innerCut e r) (innerCut e r)
  offsets : ∀ j a, R.mainOffsets j a = W.trace.path ((W.base : ℤ) +
    if j = 0 then -(innerCut e r : ℤ) else innerCut e r) a - W.trace.path W.base a
  helper : R.helper = some (W.run.block (helperInner e r) (helperOuterCut e r - helperInner e r) (helperInner e r))
  seam : e.kind = .positive → R.seam = some
    (seamChunk (W.trace.seam W.step (W.label e)).1 ((W.trace.seam W.step (W.label e)).2 - seamFar e P)
      (seamFar e P - seamNear e P + 1) (-(seamFar e P : ℤ)),
     seamChunk (W.trace.seam W.step (W.label e)).1 ((W.trace.seam W.step (W.label e)).2 + seamNear e P)
      (seamFar e P - seamNear e P + 1) (seamNear e P))
  anchors : let up : ℤ := if e.kind = .positive then (seamNear e P : ℤ) else -(seamNear e P : ℤ)
    ∃ δ₀ δ₁ : ℤ, (0 < δ₀ ∧ (δ₀ : ℝ) ≤ (e.regime.D : ℝ)*P) ∧ (0 < δ₁ ∧ (δ₁ : ℝ) ≤ (e.regime.D : ℝ)*P) ∧
      W.trace.apertureSlot W.step (W.label e + up) = some (((W.slot : ℤ) + δ₀) % (W.used.filling.1 : ℤ)).toNat ∧
      W.trace.apertureSlot W.step (W.label e - up) = some (((W.slot : ℤ) - δ₁) % (W.used.filling.1 : ℤ)).toNat ∧
      R.helperOffsets 0 = W.run.path (helperInner e r) 0 + (W.offset + δ₀) ∧
      R.helperOffsets 1 = W.run.path (helperInner e r) 1 + (δ₁ - W.offset)

end Stage

/-! ### Names of the retained flags -/

/-- Dart number `m` of a disk; the numbering depends on the disk only. -/
def dartNo (F : S08.Filling) (m : ℕ) : Option (DiskDart F.2) :=
  if h : ∃ f : ℕ → Option (DiskDart F.2), (∀ a, ∃ k < Nat.card (DiskDart F.2), f k = some a) then h.choose m else none

/-- The flag `u` is the crossed dart number `m` of the disk `C`. -/
def ChildFlag (C : EmbeddedDisk M) (m : ℕ) (u : Flag n) : Prop :=
  m < Nat.card (DiskDart C.filling.2) ∧ (dartNo C.filling m).map C.dart = some (.inl u)

/-- The flag `u` is the dart `(i,b)` of the ring which the step `face side runs` of `T` cuts off with the child `C`. -/
def RingFlag (T C : EmbeddedDisk M) (side : F14.Side) (runs : List ℕ) (i : ℕ) (b : Bool) (u : Flag n) : Prop :=
  ∃ (E : EmbeddedDisk M) (f : FaceDart C.filling.2 E.filling.2 (runWord side runs).length ≃ DiskDart T.filling.2)
    (hi : i < (runWord side runs).length), E.filling.1 + 2 = T.filling.1 + runs.length ∧
    ActiveModel T.rootState (faceFlip C.filling.2 E.filling.2) (faceNext C.filling.2 E.filling.2 (runWord side runs))
      (faceCrossed C.filling.2 E.filling.2) (.inl (.inr false)) f ∧
    (∀ a, C.dart a = T.dart (f (.inl (.inl (.inl a))))) ∧ T.dart (f (.inr (⟨i, hi⟩, b))) = .inl u

/-- Position of the outer base number `m` in the word of a ring with the runs `l` in the order of the corners;
the run at corner `m` follows it. -/
def basePos (l : List ℕ) (m : ℕ) : ℕ := (l.take m).sum + min m l.length

inductive Name
  /-- block (0 before, 1 after, 2 helper), step in the block, number of the dart of the child -/
  | child (j : Fin 3) (k m : ℕ)
  /-- block, step in the block, place in the ring -/
  | ring (j : Fin 3) (k i : ℕ) (b : Bool)
  /-- recorded chunk (`false`: labels above), place after its first outer base -/
  | chunk (c : Bool) (k : ℕ) (b : Bool)
  deriving Countable

namespace Stage
variable (W : Stage M) (e : PassageCase) (r P : ℝ)

/-- The exploration, the first step and the length of a retained block. -/
def drawn (j : Fin 3) : DrawnTrace M := if j = 2 then W.inner else W.main
def first (j : Fin 3) : ℕ :=
  if j = 0 then W.base - outerCut e r false else if j = 1 then W.base + innerCut e r else helperInner e r
def _root_.CriticalFK.P1488.count (j : Fin 3) : ℕ :=
  if j = 0 then outerCut e r false - innerCut e r else if j = 1 then outerCut e r true - innerCut e r
  else helperOuterCut e r - helperInner e r

/-- First corner of a recorded chunk. -/
def corner (c : Bool) : ℕ :=
  if c then (W.trace.seam W.step (W.label e)).2 + seamNear e P else (W.trace.seam W.step (W.label e)).2 - seamFar e P

/-- A flag of the ring of the aperture, by its place. -/
def Seam (i : ℕ) (b : Bool) (u : Flag n) : Prop := e.kind = .positive ∧ ∃ side runs,
  W.trace.steps[W.step]?.map Prod.fst = some (.face side runs) ∧
  RingFlag (W.main.state W.step) W.used side runs i b u

def Named : Name → Flag n → Prop
  | .child j k m, u => k < count e r j ∧ ChildFlag ((W.drawn j).child (W.first e r j + k)) m u
  | .ring j k i b, u => k < count e r j ∧ ∃ side runs,
      (W.drawn j).trace.steps[W.first e r j + k]?.map Prod.fst = some (.face side runs) ∧
      RingFlag ((W.drawn j).state (W.first e r j + k)) ((W.drawn j).child (W.first e r j + k)) side runs i b u
  | .chunk c k b, u => let l := (W.trace.seam W.step (W.label e)).1
      basePos l (W.corner e P c) + 1 + k < basePos l (W.corner e P c + (seamFar e P - seamNear e P + 1)) ∧
      W.Seam e (basePos l (W.corner e P c) + 1 + k) b u

/-- The omitted near flags: the main gap, the first part of the helper, the middle of the ring. -/
def Gap (u : Flag n) : Prop :=
  (∃ j ∈ W.gapSteps e r, u ∈ (W.main.state j).flags \ (W.main.state (j+1)).flags) ∨
  (∃ j < helperInner e r, u ∈ (W.inner.state j).flags \ (W.inner.state (j+1)).flags) ∨
  ∃ i b, let g := W.trace.seam W.step (W.label e)
    basePos g.1 (g.2 - seamNear e P + 1) ≤ i ∧ i ≤ basePos g.1 (g.2 + seamNear e P) ∧ W.Seam e i b u

/-- The flags of the step of the aperture: its ring and the disk in use. -/
def seamFlags : Set (Flag n) :=
  if W.step < W.trace.steps.length then (W.main.state W.step).flags \ (W.main.state (W.step+1)).flags
  else W.main.last.flags

end Stage

section Pairs
variable (W : Stage M) (W' : Stage M') (e : PassageCase) (r P : ℝ)

/-- Flags with the same name. -/
def Rel (u : Flag n) (u' : Flag n') : Prop := ∃ a, W.Named e r P a u ∧ W'.Named e r P a u'
def Out (u' : Flag n') : Prop := ¬ W'.Gap e r P u' ∧ ¬ ∃ u, Rel W W' e r P u u'
abbrev Near : Set (FlagSphere M.1.val) := fat W.disk (W.near e r P)
abbrev Far : Set (FlagSphere M.1.val) := fat W.disk (W.far e r P)

/-- The clauses of `P1492.Match` for the flags `S` of the first and `S'` of the second stage. -/
structure MatchOn (S : Set (Flag n)) (S' : Set (Flag n')) : Prop where
  right : ∀ {u u' w'}, u ∈ S → Rel W W' e r P u u' → Rel W W' e r P u w' → u' = w'
  left : ∀ {u w u'}, u' ∈ S' → Rel W W' e r P u u' → Rel W W' e r P w u' → u = w
  bit : ∀ {u u'}, u' ∈ S' → Rel W W' e r P u u' → u.2 = u'.2
  inside : ∀ {u u'}, u' ∈ S' → Rel W W' e r P u u' → u ∈ W.disk.flags ∧ u' ∈ W'.disk.flags
  gapInside : ∀ {u'}, u' ∈ S' → W'.Gap e r P u' → u' ∈ W'.disk.flags
  relGap : ∀ {u u'}, u' ∈ S' → Rel W W' e r P u u' → ¬ W'.Gap e r P u'
  first : ∀ u ∈ S, range (flagInclusion M.1.val u) ∩ W.disk.cell ⊆ Near W e r P ∨
    range (flagInclusion M.1.val u) ∩ W.disk.cell ⊆ Far W e r P ∨ ∃ u', Rel W W' e r P u u'
  stepGap : ∀ {u' p i}, u' ∈ S' → W'.Gap e r P u' → barycentric p i = 0 → flagInclusion M'.1.val u' p ∈ W'.disk.cell →
    ¬ Out W W' e r P (across M'.1.val i u') ∧
      ∀ w, Rel W W' e r P w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ Near W e r P
  stepOut : ∀ {u' p i}, u' ∈ S' → Out W W' e r P u' → barycentric p i = 0 → flagInclusion M'.1.val u' p ∈ W'.disk.cell →
    ¬ W'.Gap e r P (across M'.1.val i u') ∧
      ∀ w, Rel W W' e r P w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ Far W e r P
  step : ∀ {u u' p i}, u' ∈ S' → Rel W W' e r P u u' → barycentric p i = 0 →
    flagInclusion M'.1.val u' p ∈ W'.disk.cell →
    Rel W W' e r P (across M.1.val i u) (across M'.1.val i u') ∨
    (flagInclusion M.1.val u p ∈ Near W e r P ∧ ¬ Out W W' e r P (across M'.1.val i u') ∧
      ∀ w, Rel W W' e r P w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ Near W e r P) ∨
    (flagInclusion M.1.val u p ∈ Far W e r P ∧ ¬ W'.Gap e r P (across M'.1.val i u') ∧
      ∀ w, Rel W W' e r P w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ Far W e r P)

/-- The near and the far side in the second stage. -/
abbrev NSide : Set (FlagSphere M'.1.val) := NN W.disk W'.disk (W.near e r P) (Rel W W' e r P) (W'.Gap e r P)
abbrev FSide : Set (FlagSphere M'.1.val) := FF W.disk W'.disk (W.far e r P) (Rel W W' e r P) (Out W W' e r P)

/-- The same place in both stages: one retained point, or both near, or both far. -/
def Same (x : FlagSphere M.1.val) (x' : FlagSphere M'.1.val) : Prop :=
  P1492.Pair (M := M) (M' := M') (Rel W W' e r P) x x' ∨
  (x ∈ starHull W.disk (W.near e r P) ∧ x' ∈ NSide W W' e r P) ∨
  (x ∈ starHull W.disk (W.far e r P) ∧ x' ∈ FSide W W' e r P)

/-- Two stages with one regular record; the first one is an ordinary sample. -/
structure Twins (R : PassageRecord) : Prop where
  regular : RegularRecord e r P R
  ok : W.Ok e r P
  ok' : W'.Ok e r P
  whole : W.Whole
  reads : W.Reads e r P R
  reads' : W'.Reads e r P R
  blue : W.disk.blue = W'.disk.blue

end Pairs

theorem match_of {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {S : Set (Flag n)} {S' : Set (Flag n')}
    (h1 : MatchOn W W' e r P S S') (h2 : MatchOn W W' e r P Sᶜ S'ᶜ) :
    P1492.Match W.disk W'.disk (Near W e r P) (Far W e r P) (Rel W W' e r P) (W'.Gap e r P) (Out W W' e r P) := by
  have hin : ∀ {u u'}, Rel W W' e r P u u' → u ∈ W.disk.flags ∧ u' ∈ W'.disk.flags := fun {u u'} h =>
    (em (u' ∈ S')).elim (fun hs => h1.inside hs h) fun hs => h2.inside hs h
  exact {
    right := fun {u u' w'} a b => (em (u ∈ S)).elim (fun hs => h1.right hs a b) fun hs => h2.right hs a b
    left := fun {u w u'} a b => (em (u' ∈ S')).elim (fun hs => h1.left hs a b) fun hs => h2.left hs a b
    bit := fun {u u'} a => (em (u' ∈ S')).elim (fun hs => h1.bit hs a) fun hs => h2.bit hs a
    cases := fun u' => by
      by_cases h : W'.Gap e r P u'
      · exact .inl h
      · by_cases h' : ∃ u, Rel W W' e r P u u'
        exacts [.inr (.inr h'), .inr (.inl ⟨h, h'⟩)]
    relGap := fun {u u'} a => (em (u' ∈ S')).elim (fun hs => h1.relGap hs a) fun hs => h2.relGap hs a
    relOut := fun {u u'} a b => b.2 ⟨u, a⟩
    gapOut := fun a b => b.1 a
    first := fun u => (em (u ∈ S)).elim (h1.first u) (h2.first u)
    cell := fun h p => iff_of_true (P1487.flag_cell (hin h).1 ⟨p, rfl⟩) (P1487.flag_cell (hin h).2 ⟨p, rfl⟩)
    flags := fun h _ => (hin h).2
    stepGap := fun {u' p i} => (em (u' ∈ S')).elim (fun hs => h1.stepGap hs) fun hs => h2.stepGap hs
    stepOut := fun {u' p i} => (em (u' ∈ S')).elim (fun hs => h1.stepOut hs) fun hs => h2.stepOut hs
    step := fun {u u' p i} => (em (u' ∈ S')).elim (fun hs => h1.step hs) fun hs => h2.step hs }

end CriticalFK.P1488
