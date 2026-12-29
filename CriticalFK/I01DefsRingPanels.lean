import CriticalFK.ST4Finite
import CriticalFK.I01DefsMosaicRequests

/-! Ring pieces keep cyclic base occurrences. A designated chunk is cut in
the run order, not by sorting the labels of embedded vertices or triangles. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.I01

structure RingPanel {n : ℕ+} (M : ST1.Decorated n) where
  length : ℕ
  outer : ℕ
  baseIndex : Fin length → ℕ
  flag : Fin length → Option (ST1.Flag n)
  /-- Occurrence label of the disk edge glued to the base; none is a default. -/
  label : Fin length → Option ℕ
  outerBase : Fin length → Bool

def emptyPanel {n : ℕ+} (M : ST1.Decorated n) : RingPanel M :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def crossedFlag {n : ℕ+} {M : ST1.Decorated n} :
    S03.TutteSide M → Option (ST1.Flag n)
  | .inl t => some t
  | .inr _ => none

/-- Reuses exactly the selection predicate in `embeddedCut`. -/
def centralPanel (x : PalmSample) : RingPanel (ST1.representative x.2.1.1.1) :=
  let m := markedLoop x
  let M := ST1.representative m.map
  let k := palmBlue x
  let l := palmRed x
  match S03.selectedCut m k l with
  | none => emptyPanel M
  | some q =>
    if h : ∃ e, RingInOriginal m q.1 q.2.1 q.2.2 e then
      let e := h.choose
      ⟨k+l, k,
        (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (e.symm (.inr (i,q.1.val i)))),
        (fun i => (S03.ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (e.symm a))),
        q.1.val⟩
    else emptyPanel M

/-- Finite incidence specification for the panel exposed by one actual face
step. It does not read passage costs, a metric limit, or a density assertion. -/
def FacePanelIdentification {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1)) (s : F14.Side) (runs : List ℕ)
    (D E : EmbeddedDisk (ST1.representative x.1.1))
    (e : FaceDart D.filling.2 E.filling.2 (runWord s runs).length ≃
      S03.DiskDart z.disk.filling.2) : Prop :=
  ActiveModel z (faceFlip D.filling.2 E.filling.2)
    (faceNext D.filling.2 E.filling.2 (runWord s runs))
    (faceCrossed D.filling.2 E.filling.2) (.inl (.inr false)) e ∧
  (∀ a, D.dart a = z.disk.dart (e (.inl (.inl (.inl a))))) ∧
  (∀ a, E.dart a = z.disk.dart (e (.inl (.inl (.inr a)))))

def facePanel {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1))
    (a : PeelEvent (ST1.representative x.1.1)) :
    RingPanel (ST1.representative x.1.1) :=
  match a.step with
  | .bridge _ _ => emptyPanel _
  | .face s runs =>
    if h : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e then
      let w := runWord s runs
      let e := h.choose
      ⟨w.length, runs.length,
        (fun i => let j := (w.take (i.val+1)).count true - 1
          if s = .left then j else runs.length-1-j),
        (fun i => crossedFlag (z.disk.dart (e (.inr (i,w[i]))))),
        (fun i => (faceBase a.child.filling.2 a.after.disk.filling.2 w i).map
          (fun b => sideNumber (z.disk.dart (e b)))),
        (fun i => w[i])⟩
    else emptyPanel _

def RingPanel.sliceFlags {n : ℕ+} {M : ST1.Decorated n}
    (r : RingPanel M) (lo hi : ℕ) : Set (ST1.Flag n) :=
  {t | ∃ i : Fin r.length, lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧
    ∃ u, r.flag i = some u ∧ S03.triangleOf M t = S03.triangleOf M u}

def RingPanel.slice {n : ℕ+} {M : ST1.Decorated n}
    (r : RingPanel M) (lo hi : ℕ) : Set (ST1.FlagSphere M.1.val) :=
  ⋃ t ∈ r.sliceFlags lo hi, Set.range (ST1.flagInclusion M.1.val t)

/-- Exposed labels of a slice on one side of the ring, indexed from the first
base of that slice, in the cyclic order of the ring word. -/
def RingPanel.interface {n : ℕ+} {M : ST1.Decorated n}
    (r : RingPanel M) (lo hi : ℕ) (outer : Bool) : List (ℕ × ℕ) :=
  (((List.finRange r.length).filter fun i =>
    lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = outer).filterMap
      r.label).zipIdx

def MosaicPiece.panel {x : PalmSample} (p : MosaicPiece x) :
    RingPanel (ST1.representative x.2.1.1.1) :=
  match p.request with
  | .central _ _ => centralPanel x
  | _ => match p.before, p.events.head? with
    | some z, some e => facePanel x.2.1 z e
    | _, _ => emptyPanel _

/-- The active physical side includes both half-flags for an uncrossed edge. -/
def activeEdgeTrace {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) :
    Set (ST1.FlagSphere M.1.val) :=
  ⋃ a : S03.DiskDart z.disk.filling.2,
    ⋃ (_ : sideNumber (z.disk.dart a) = z.frame.active),
      tutteSideTrace M (z.disk.dart a)

def exposedOperation {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1))
    (e : PeelEvent (ST1.representative x.1.1)) :
    Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  match e.step with
  | .bridge _ _ => activeEdgeTrace z
  | .face _ _ => (facePanel x z e).slice 0 (facePanel x z e).outer ∪ activeEdgeTrace z

def MosaicPiece.eventBefore {x : PalmSample} (p : MosaicPiece x) (i : ℕ) :
    Option (PeelState (ST1.representative x.2.1.1.1)) :=
  if i = 0 then p.before else (p.events[i-1]?).map (·.after)

/-- The raw sweep includes its ordinary attached disks. A designated face
keeps its ring only; its filling is a separate child in the same fan. -/
def MosaicPiece.cell {x : PalmSample} (p : MosaicPiece x) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  match p.request with
  | .fresh _ => ∅
  | .central _ _ | .chunk _ _ _ _ => p.panel.slice p.outerStart p.outerStop
  | .face _ _ => p.panel.slice 0 p.panel.outer
  | .terminal _ _ => (p.after.map (·.disk.cell)).getD ∅
  | .sweep _ _ _ =>
      ⋃ i : Fin p.events.length,
        p.events[i].child.cell ∪
          ((p.eventBefore i).map (fun z => exposedOperation x.2.1 z p.events[i])).getD ∅
  | .bridge _ _ => (p.before.map activeEdgeTrace).getD ∅

/-- The complete primal/dual incidence star at every corner in the piece,
including corners on exposed tree edges and point disks. -/
def MosaicPiece.star {x : PalmSample} (p : MosaicPiece x) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  let M := ST1.representative x.2.1.1.1
  ⋃ t : ST1.Flag (ST4.size x.1), ⋃ (_ : ∃ i : Fin 3,
    ST1.flagInclusion M.1.val t (ST1.triangleCorner i) ∈ p.cell),
      Set.range (ST1.flagInclusion M.1.val t)

def MosaicPiece.placedCell {x : PalmSample} (p : MosaicPiece x) : Set ST1.Sphere :=
  ST4.uniformization (ST1.representative x.2.1.1.1).1 x.2.1.1.2 '' p.cell

def MosaicPiece.placedStar {x : PalmSample} (p : MosaicPiece x) : Set ST1.Sphere :=
  ST4.uniformization (ST1.representative x.2.1.1.1).1 x.2.1.1.2 '' p.star

theorem freshPiece_cell {x : PalmSample} (p : MosaicPiece x) (a : S12.Address)
    (h : p.request = .fresh a) : p.cell = ∅ := by
  simp [MosaicPiece.cell, h]

theorem emptyPanel_slice {n : ℕ+} (M : ST1.Decorated n) (lo hi : ℕ) :
    (emptyPanel M).slice lo hi = ∅ := by
  ext x
  simp [RingPanel.slice, RingPanel.sliceFlags, emptyPanel]

end CriticalFK.I01
