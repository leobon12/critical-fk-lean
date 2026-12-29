import CriticalFK.P1948Repair
import CriticalFK.P595Test

/-! P1948: the reading Ψ of one finite disk. A disk is cut by its exploration into PIECES with names: whole cells of callers below it, and windows
of the exploration of a caller between the detachments of two of its children. Finitely many cells of callers do not cover the disk (the trunk and
the rings stay over); cells and windows do. A CODE gives to finitely many pieces a place, a rational union of balls. The costs are those of walks
and curves in the disk which are accepted by a spatial test for SOME drawing which puts every named piece at its place. Nothing here knows the
true drawing, the root of the disk or the names of its flags. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open I01 P1768

/-- A piece: the caller at address e below the disk; `none` is its cell, `some (i,i')` its window between the children i and i'. -/
abbrev Piece := S12.Address × Option (Option ℕ × Option ℕ)

section Finite
variable {k : ℕ} (x : FiniteSample k)

/-- Step l of the exploration of d detaches the child number i. -/
def Out (d : FanCaller (ST1.representative x.1.1)) (i l : ℕ) : Prop :=
  ∃ e, (callerTrace x d)[l]? = some e ∧ (callerChildren x d)[i]? = some (detachedCaller x d e)

/-- Step l comes after the detachment of i (`none`: after the start). -/
def Past (d : FanCaller (ST1.representative x.1.1)) (i : Option ℕ) (l : ℕ) : Prop := ∀ n ∈ i, ∃ l₀ < l, Out x d n l₀

/-- Step l comes before the detachment of i (`none`: before the end). -/
def Ahead (d : FanCaller (ST1.representative x.1.1)) (i : Option ℕ) (l : ℕ) : Prop := ∀ n ∈ i, ∃ l₁ > l, Out x d n l₁

/-- What is left when the exploration of d stops. -/
def lastDisk (d : FanCaller (ST1.representative x.1.1)) : EmbeddedDisk (ST1.representative x.1.1) :=
  (((callerTrace x d).getLast?).map (·.after.disk)).getD d.disk

/-- The part of the disk of d which is taken off strictly between the detachments of i and i'; the window up to the end has the rest too. -/
def windowCell (d : FanCaller (ST1.representative x.1.1)) (i i' : Option ℕ) :
    Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  {q | ∃ l e, (callerTrace x d)[l]? = some e ∧ Past x d i l ∧ Ahead x d i' l ∧
    (q ∈ e.child.cell ∨ ∃ z, P872.before (P872.start x d) (callerTrace x d) l = some z ∧ q ∈ exposedOperation x z e)} ∪
  {q | i' = none ∧ Past x d i (callerTrace x d).length ∧ q ∈ (lastDisk x d).cell}

def pieceCell (c : FanCaller (ST1.representative x.1.1)) (w : Piece) : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  match descendCaller x c w.1, w.2 with
  | none, _ => ∅
  | some d, none => d.disk.cell
  | some d, some (i,i') => windowCell x d i i'

/-- Child n of the caller of a window is detached inside the window. For a cell the only "child" is the caller itself. -/
def Member (c : FanCaller (ST1.representative x.1.1)) (w : Piece) (n : ℕ) : Prop :=
  match w.2 with
  | none => n = 0
  | some (i,i') => ∃ d, descendCaller x c w.1 = some d ∧ ∃ l, Out x d n l ∧ Past x d i l ∧ Ahead x d i' l

/-- The address, below the disk, of the caller which `Member` speaks about. -/
def memberAddress (w : Piece) (n : ℕ) : S12.Address := match w.2 with
  | none => w.1
  | some _ => w.1 ++ [n]

/-- The closed full flags of a disk. -/
def inner (D : EmbeddedDisk (ST1.representative x.1.1)) : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  ⋃ t ∈ D.flags, range (ST1.flagInclusion (ST1.representative x.1.1).1.val t)

/-- The sides of flags of the disk behind which the disk ends. -/
def rim (D : EmbeddedDisk (ST1.representative x.1.1)) : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  {q | ∃ t ∈ D.flags, ∃ i, ST1.across (ST1.representative x.1.1).1.val i t ∉ D.flags ∧
    ∃ p, ST1.barycentric p i = 0 ∧ q = ST1.flagInclusion (ST1.representative x.1.1).1.val t p}

/-- The flags of the disk which touch a set. -/
def touch (D : EmbeddedDisk (ST1.representative x.1.1)) (A : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val)) :
    Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  ⋃ t ∈ {t ∈ D.flags | (range (ST1.flagInclusion (ST1.representative x.1.1).1.val t) ∩ A).Nonempty},
    range (ST1.flagInclusion (ST1.representative x.1.1).1.val t)

/-- Two layers of flags around a set: a triangle pair which is exposed when a child is detached lies in the star of the child. -/
def star (D : EmbeddedDisk (ST1.representative x.1.1)) (A : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val)) :
    Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) := touch x D (touch x D A)

/-- A code: pieces with an inner place v and an outer place U, and the ends of loop clauses which may lie outside of the disk. -/
abbrev Code := List (Piece × ℕ × ℕ) × List ℕ

/-- The point y is a possible place of the point p of the disk. -/
def Fits (c : FanCaller (ST1.representative x.1.1)) (C : Code) (p : ST1.FlagSphere (ST1.representative x.1.1).1.val)
    (y : ST1.Sphere) : Prop := ∀ w ∈ C.1, p ∈ star x c.disk (pieceCell x c w.1) → y ∈ ballUnion w.2.2

/-- Every flag of the disk lies in the star of a piece of the code. -/
def Covers (c : FanCaller (ST1.representative x.1.1)) (C : Code) : Prop :=
  ∀ t ∈ c.disk.flags, ∃ w ∈ C.1,
    (range (ST1.flagInclusion (ST1.representative x.1.1).1.val t) ∩ touch x c.disk (pieceCell x c w.1)).Nonempty

/-- The path runs in the open disk, and some drawing which fits the code is accepted by the test. -/
def Shows (c : FanCaller (ST1.representative x.1.1)) (C : Code) (q r : ℕ)
    (p : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val) : Prop :=
  (∀ s ∈ Icc (0:ℝ) 1, p s ∈ inner x c.disk \ rim x c.disk) ∧
    ∃ y : ℝ → ST1.Sphere, (∀ s ∈ Icc (0:ℝ) 1, Fits x c C (p s) (y s)) ∧ (tests q r).Accepts y

/-- The point a can be joined to the rim inside the disk without meeting P. -/
def ToRim (D : EmbeddedDisk (ST1.representative x.1.1)) (P : Set (ST1.FlagSphere (ST1.representative x.1.1).1.val))
    (a : ST1.FlagSphere (ST1.representative x.1.1).1.val) : Prop :=
  ∃ b ∈ rim x D, JoinedIn (inner x D \ P) a b

/-- An end of a loop clause: a point of the disk which can be drawn in A. -/
def EndAt (c : FanCaller (ST1.representative x.1.1)) (C : Code) (A : Set ST1.Sphere)
    (a : ST1.FlagSphere (ST1.representative x.1.1).1.val) : Prop :=
  a ∈ inner x c.disk ∧ ∃ y ∈ A, Fits x c C a y

/-- `S12.Encloses` inside the disk. The number m is the place of the pair in the list of loop clauses: `2m ∈ C.2` allows that the first end lies
outside of the disk, `2m+1 ∈ C.2` the same for the second. -/
def Separates (c : FanCaller (ST1.representative x.1.1)) (C : Code) (p : ℝ → ST1.FlagSphere (ST1.representative x.1.1).1.val)
    (m : ℕ) (A B : Set ST1.Sphere) : Prop :=
  p 0 = p 1 ∧
    ((∃ a b, EndAt x c C A a ∧ EndAt x c C B b ∧ ¬ JoinedIn (inner x c.disk \ p '' Icc 0 1) a b ∧
      ¬ (ToRim x c.disk (p '' Icc 0 1) a ∧ ToRim x c.disk (p '' Icc 0 1) b)) ∨
    (∃ a, EndAt x c C A a ∧ 2*m+1 ∈ C.2 ∧ ¬ ToRim x c.disk (p '' Icc 0 1) a) ∨
    ∃ b, EndAt x c C B b ∧ 2*m ∈ C.2 ∧ ¬ ToRim x c.disk (p '' Icc 0 1) b)

/-! ### Walks of one colour, as lists of half edges -/

/-- Corner of a flag where the walk is: a vertex (0) or a face (2). -/
def endCorner (u : Bool) : Fin 3 := if u then 0 else 2

/-- From this corner to the midpoint of the edge. -/
def halfEdge (u : Bool) (s : ℝ) : ST1.Triangle := if u then edgeTriangle s else
  ⟨(max 0 (min 1 s),1 - max 0 (min 1 s)), by
    simp only [ST1.triangleSet, mem_ofPred_eq]
    exact ⟨le_max_left _ _, by linarith [max_le (by norm_num : (0:ℝ) ≤ 1) (min_le_left 1 s)], by linarith⟩⟩

variable {x} in
/-- One edge: along the flag t to the midpoint, and back along the flag on the other side of the midpoint. -/
def edgeAlong (u : Bool) (t : ST1.Flag (ST4.size k)) (s : ℝ) : ST1.FlagSphere (ST1.representative x.1.1).1.val :=
  if s ≤ 1/2 then ST1.flagInclusion _ t (halfEdge u (2*s)) else
    ST1.flagInclusion _ (ST1.across (ST1.representative x.1.1).1.val (endCorner u) t) (halfEdge u (2-2*s))

/-- A start and a list of flags. -/
abbrev FlagWalk (k : ℕ) := ST1.Flag (ST4.size k) × List (ST1.Flag (ST4.size k))

/-- All flags lie in the disk, and each edge begins where the last one ends. -/
def FlagWalk.Good (D : EmbeddedDisk (ST1.representative x.1.1)) (u : Bool) (w : FlagWalk k) : Prop :=
  w.1 ∈ D.flags ∧ (∀ t ∈ w.2, t ∈ D.flags ∧ ST1.across (ST1.representative x.1.1).1.val (endCorner u) t ∈ D.flags) ∧
  (∀ t ∈ w.2.head?, edgeAlong (x := x) u t 0 = edgeAlong u w.1 0) ∧
  ∀ i t t', w.2[i]? = some t → w.2[i+1]? = some t' → edgeAlong (x := x) u t 1 = edgeAlong u t' 0

def FlagWalk.path (u : Bool) (w : FlagWalk k) (s : ℝ) : ST1.FlagSphere (ST1.representative x.1.1).1.val :=
  if w.2 = [] ∨ s ≤ 0 then edgeAlong u w.1 0 else
    if 1 ≤ s then edgeAlong u (w.2.getLast?.getD w.1) 1 else
      edgeAlong u (w.2[⌊s * w.2.length⌋₊]?.getD w.1) (s * w.2.length - ⌊s * w.2.length⌋₊)

/-- Least cost of a walk of colour u in the disk which the test q with buffer r accepts for some drawing which fits. -/
def walkCost (c : FanCaller (ST1.representative x.1.1)) (C : Code) (q r : ℕ) (u : Bool) (T : ℝ) : ℝ≥0∞ :=
  ⨅ w ∈ {w : FlagWalk k | w.Good x c.disk u ∧ Shows x c C q r (w.path x u) ∧
    ∀ m A, (tests q r).loops[m]? = some A → Separates x c C (w.path x u) m A.1 A.2}, ENNReal.ofReal ((w.2.length : ℝ) / T)

/-- Extremal length of the curves in the disk which the test accepts for some drawing which fits. -/
def curveCost (c : FanCaller (ST1.representative x.1.1)) (C : Code) (q r : ℕ) (T : ℝ) : ℝ≥0∞ :=
  S15.extremalLength (ENNReal.ofReal T • S15.roundArea) {γ | ∃ p, Shows x c C q r p ∧
    ∀ s ∈ Icc (0:ℝ) 1, ST4.uniformization (ST1.representative x.1.1).1 x.1.2 (p s) = S12.curveRead γ s}

/-! ### The list of all readings -/

/-- `inl (w,n)`: is n a member of w. `inr (inl C)`: does C leave a flag uncovered. `inr (inr ((C,q,r),u,l,e))`: a cost with label l, along walks of
the colour of the disk if u, of the other colour if not; e asks for the extremal length. -/
abbrev Query := (Piece × ℕ) ⊕ Code ⊕ ((Code × ℕ × ℕ) × Bool × ℕ × Bool)

def answer (c : FanCaller (ST1.representative x.1.1)) (T : (ℕ → ℝ) × (ℕ → ℝ)) : Query → ℝ≥0∞
  | .inl (w,n) => if Member x c w n then 1 else 0
  | .inr (.inl C) => if Covers x c C then 0 else 1
  | .inr (.inr ((C,q,r),u,l,false)) => walkCost x c C q r (u == c.disk.blue) (T.1 l)
  | .inr (.inr ((C,q,r),_,l,true)) => curveCost x c C q r (T.2 l)

/-- All costs of the disk of the caller c. -/
def reading (c : FanCaller (ST1.representative x.1.1)) (T : (ℕ → ℝ) × (ℕ → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ((Encodable.decode (α := Query) n).map (answer x c T)).getD 0
end Finite

/-- **The reading Ψ**: `reading` of the fresh caller of the disk in the capped map, with the tape of the disk. -/
def Psi : DiskReading := fun T D n => match joinedDisk D.1.2 with
  | none => 0
  | some J => reading (J.sample,D.2) (freshCaller (J.sample,D.2) J.interior true) T n

end CriticalFK.P1948
