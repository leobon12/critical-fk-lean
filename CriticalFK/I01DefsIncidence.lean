import CriticalFK.I01DefsFinite
import CriticalFK.I01DefsDiskSurgery

/-! Occurrence-level finite adapters. A physical loop key is unchanged when
another route reaches it. Disk embeddings retain the actual Tutte darts. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Fixed injective numbering of original flags, independent of any route. -/
def flagNumber {n : ℕ+} (t : ST1.Flag n) : ℕ :=
  4 * t.1.1.val + 2 * (if t.1.2 then 1 else 0) + (if t.2 then 1 else 0)

/-- Least original flag on the physical FK interface. -/
def physicalLoopKey {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) : ℕ :=
  sInf {i : ℕ | ∃ u : ST1.Flag n, flagNumber u = i ∧
    (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u =
      (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t}

def physicalDirection {k : ℕ} (x : FiniteSample k) (t : ST1.Flag (ST4.size k)) : Bool :=
  loopSign x.2 (physicalLoopKey (ST1.representative x.1.1) t)

/-- Data for an embedded disk; no incidence or probability theorem is a field.
The anchor records the point disk even though it has no darts. -/
structure EmbeddedDisk {n : ℕ+} (M : ST1.Decorated n) where
  filling : S08.Filling
  dart : S03.DiskDart filling.2 → S03.TutteSide M
  anchor : ST1.Flag n
  blue : Bool

/-- An exact cut witness expressed on the original FK flags, without a second
uniformization or an independently relabelled map. -/
def RingInOriginal {n : ℕ+} (m : S03.MarkedLoop n) {k l : ℕ}
    (w : S03.RingWord k l) (D : S03.Disk k) (E : S03.Disk l)
    (e : S03.TutteSide (ST1.representative m.map) ≃ S03.RingDart D E) : Prop :=
  (∀ a, e (S03.tutteFlip (ST1.representative m.map) a) = S03.ringFlip D E (e a)) ∧
  (∀ a, e (S03.tutteNext (ST1.representative m.map) a) = S03.ringNext w D E (e a)) ∧
  (∀ a, (∃ t, a = Sum.inl t) ↔ S03.ringCrossed D E (e a)) ∧
  ∃ i : Fin (k+l), i.val = 0 ∧ e (.inl m.start) = .inr (i,true)

/-- The chosen owner cut and its exact dart identification. Failure is explicit.
Only finite combinatorial equalities occur in the selection predicate. -/
def embeddedCut {n : ℕ+} (m : S03.MarkedLoop n) :
    Option (EmbeddedDisk (ST1.representative m.map) ×
      EmbeddedDisk (ST1.representative m.map)) := do
  let k := S03.bluePerimeter (ST1.representative m.map) m.loop
  let l := S03.redPerimeter (ST1.representative m.map) m.loop
  let q ← S03.selectedCut m k l
  if h : ∃ e, RingInOriginal m q.1 q.2.1 q.2.2 e then
    let e := h.choose
    some (⟨⟨k,q.2.1⟩, fun a => e.symm (.inl (.inl a)), m.start, true⟩,
      ⟨⟨l,q.2.2⟩, fun a => e.symm (.inl (.inr a)), m.start, false⟩)
  else none

/-- An actual original triangle is retained when one of its crossed darts is
an interior dart of the disk. The boundary is excluded before the face orbit
is read; the point disk therefore has no triangles. -/
def EmbeddedDisk.triangles {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) : Set (S03.TutteTriangle M) :=
  {q | ∃ a : S03.DiskDart D.filling.2,
    (∀ i < D.filling.1, S03.boundaryDart D.filling.2 i ≠ some a) ∧
    ∃ t, D.dart a = .inl t ∧ S03.triangleOf M t = q}

/-- Full flag faces, including both halves of every Tutte triangle. -/
def EmbeddedDisk.flags {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) : Set (ST1.Flag n) :=
  {t | S03.triangleOf M t ∈ D.triangles}

/-- The whole geometric edge of an original Tutte dart. Monochromatic bases
contain both flag half-edges, including bridges with no interior triangle. -/
def tutteSideTrace {n : ℕ+} (M : ST1.Decorated n) :
    S03.TutteSide M → Set (ST1.FlagSphere M.1.val)
  | .inl t => ST1.flagInclusion M.1.val t ''
      {p : ST1.Triangle | ST1.barycentric p 1 = 0}
  | .inr q =>
      let t := S03.triangleFlag M q
      let i : Fin 3 := if t.1.1 ∈ M.2 then 2 else 0
      (ST1.flagInclusion M.1.val t '' {p | ST1.barycentric p i = 0}) ∪
      (ST1.flagInclusion M.1.val (S03.seam M t) ''
        {p | ST1.barycentric p i = 0})

def EmbeddedDisk.edgeSkeleton {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) : Set (ST1.FlagSphere M.1.val) :=
  ⋃ a : S03.DiskDart D.filling.2, tutteSideTrace M (D.dart a)

/-- Physical cells include flag faces, the complete edge skeleton, and the
anchor of a POINT disk. A tree disk can have edges and no interior triangles.
At positive perimeter the anchor is a free choice and belongs to no cell. -/
def EmbeddedDisk.cell {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) : Set (ST1.FlagSphere M.1.val) :=
  (⋃ t ∈ D.flags, Set.range (ST1.flagInclusion M.1.val t)) ∪ D.edgeSkeleton ∪
    {q | D.filling.1 = 0 ∧
      q = ST1.flagInclusion M.1.val D.anchor (ST1.triangleCorner (if D.blue then 0 else 2))}

/-- A flag of the triangle outside of the disk at its boundary slot 0. A boundary
dart is itself the base side of that triangle (`S03.ringNext` leads from it into the
ring), so no flip is taken. For a disk at its birth the surrounding loop crosses this
triangle. A point disk has no slot; every flag at an isolated vertex lies on that loop. -/
def EmbeddedDisk.outerFlag {n : ℕ+} {M : ST1.Decorated n}
    (D : EmbeddedDisk M) : ST1.Flag n :=
  match S03.boundaryDart D.filling.2 0 with
  | none => D.anchor
  | some a => match D.dart a with
    | .inl t => t
    | .inr q => S03.triangleFlag M q

theorem physicalLoopKey_eq {n : ℕ+} (M : ST1.Decorated n) (t u : ST1.Flag n)
    (h : (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t =
      (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u) :
    physicalLoopKey M t = physicalLoopKey M u := by
  simp only [physicalLoopKey, h]

theorem reroot_zero (D : S03.Disk 0) (i : ℕ) : reroot D i = some D := by
  have h : ∃ E, IsReroot D E i := ⟨D, by simp [IsReroot]⟩
  have he : h.choose = D := by simpa [IsReroot] using h.choose_spec.symm
  simp only [reroot, dif_pos h, he]

end CriticalFK.I01
