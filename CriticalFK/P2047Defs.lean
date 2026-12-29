import CriticalFK.P1856Plan
import CriticalFK.P2138
import CriticalFK.P2134
import CriticalFK.P593Rank
import CriticalFK.P1295Defs
import CriticalFK.P2046Defs

/-! P2047, notions. A piece of the block which is a sweep or a (part of a) ring is a row of `size` cells (steps, outer bases); `run lo hi` is the union of the cells
from lo to hi. A hint divides every such piece into M equal parts. For each part it names a ball; where a sweep has a large jump, two balls and the number e of the disk
cut off there: one ball for the steps before this disk, one for the steps after it. What a hint says is checked in the limit with the signature alone (`Fits`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856

/-! ### Cells of a piece -/
section piece
variable {x : PalmSample}

/-- Number of cells: steps of a sweep, outer bases of a ring. -/
def size (p : MosaicPiece x) : ℕ := match p.request with
  | .sweep _ _ _ => p.events.length
  | .chunk _ _ _ _ | .central _ _ => p.outerStop - p.outerStart
  | .face _ _ => p.panel.outer
  | _ => 0

/-- The cells from lo to hi. -/
def run (p : MosaicPiece x) (lo hi : ℕ) : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) := match p.request with
  | .sweep _ _ _ => {z | ∃ y e, lo ≤ y ∧ y < hi ∧ p.events[y]? = some e ∧
      (z ∈ e.child.cell ∨ ∃ b, p.eventBefore y = some b ∧ z ∈ exposedOperation x.2.1 b e)}
  | .chunk _ _ _ _ | .central _ _ => p.panel.slice (p.outerStart + lo) (p.outerStart + hi)
  | .face _ _ => p.panel.slice lo hi
  | _ => ∅

/-- First outer base of the piece. -/
def base (p : MosaicPiece x) : ℕ := match p.request with
  | .face _ _ => 0
  | _ => p.outerStart

/-- The triangles of the slice, in the order of the panel. -/
def places (p : MosaicPiece x) : List (Fin p.panel.length) :=
  (List.finRange p.panel.length).filter fun i => base p ≤ p.panel.baseIndex i ∧ p.panel.baseIndex i < base p + size p

/-- The side number n of the piece stands in the cell number l. -/
def Sits (p : MosaicPiece x) (n l : ℕ) : Prop := match p.request with
  | .sweep _ _ _ => ∃ e l', p.events[l]? = some e ∧ l' < P2138.fullLen (eventDecoration e) ∧
      n = (((p.events.map eventDecoration).take l).map P2138.fullLen).sum + l'
  | .chunk _ _ _ _ | .central _ _ | .face _ _ => ∃ i, (places p)[n]? = some i ∧ p.panel.baseIndex i = base p + l
  | _ => False

end piece

/-- Sweep or ring, by the kind of the request (`requestKind`). -/
def Long (κ : ℕ) : Prop := κ = 1 ∨ κ = 3 ∨ κ = 4 ∨ κ = 5

section scene
variable (S : Scene)

/-- The drawn cells of the piece k. -/
def drawn (k lo hi : ℕ) : Set ST1.Sphere := S.real.placement '' ((S.piece k).map fun p => run p lo hi).getD ∅

def count (k : ℕ) : ℕ := ((S.piece k).map size).getD 0

/-- The place (k,n) of the raw block stands in the cell l of the piece k. -/
def At (k n l : ℕ) : Prop := ∃ p, S.piece k = some p ∧ Sits p n l

/-- The disk number e of the block is cut off by the step number m of the piece k. -/
def CutBy (k e m : ℕ) : Prop := ∃ (D : S13.TaggedDisk) (r : ℕ), (P2138.rawDisks S.data.2)[e]? = some (D,(true,r,m)) ∧
  P2138.placeIn (P2138.kindsOf S.data.1) 1 r = some k

/-- A scene which can stand for its data: it fits, and its code has a good realization, so that all scenes with these data have the same sides of the rings. -/
def Good : Prop := S.Fit ∧ ∃ x P m, P2134.Model S.code x P m

end scene

/-! ### Hints -/

/-- A ball; at a jump also a window, the number of the disk and a second ball. -/
abbrev Mark := RationalBall × Option ((ℚ × ℚ) × ℕ × RationalBall)
/-- Bound for the terminals, number M of the parts, marks of the parts (k,t) (piece, part). -/
abbrev Hint := ℕ × ℕ × List ((ℕ × ℕ) × Mark)

def Mark.next (q : Mark) : ℕ := (q.2.map fun r => r.2.1 + 1).getD 0
def Mark.balls (q : Mark) : List RationalBall := q.1 :: (q.2.map fun r => r.2.2).toList

/-- All disks before this number are taken away. -/
def bound (h : Hint) : ℕ := h.1 + (h.2.2.map fun q => q.2.next).sum

def hintOf (n : ℕ) : Hint := (Encodable.decode n).getD (0,0,[])

/-! ### What is seen in the limit -/

/-- Number of the type, values and entries, places of the parts. -/
abbrev View := ℕ × EntryData × (ℕ × ℚ × ℚ → ℕ → Bool)

def view (σ : LocalSignature) : View := (σ.1,σ.2.1,fun q => σ.2.2 (Encodable.encode (Sum.inr q : RefineCode)))

/-- Number of the rows, from the number of the type. -/
def dimOf (ν : ℕ) : ℕ := if h : ∃ q, localNumber q = ν then h.choose.1.dim h.choose.2 else 0

/-- Path, duration of the sweep number r, perimeter of the entry e. -/
def pathAt (v : View) (r : ℕ) : S12.SidePath := v.2.1.1.2 r
def timeAt (v : View) (r : ℕ) : ℝ := v.2.1.1.1 (dimOf v.1 + r)
def sizeAt (v : View) (e : ℕ) : ℝ := P1295.nodePerim (v.2.1.2.2 e [])

/-- The path has a jump of size x before the time y, and only one. -/
def Soon (w : S12.SidePath) (x y : ℝ) : Prop := ∃ T : ℝ≥0, (T : ℝ) ≤ y ∧ ∃ s < T, 0 < x ∧ P1294.jumpSize w s = x ∧ ∀ r < T, P1294.jumpSize w r = x → r = s

/-- The disk e is cut off by the sweep r before the fraction u of its time. -/
def Before (v : View) (r e : ℕ) (u : ℚ) : Prop := Soon (pathAt v r) (sizeAt v e) (u * timeAt v r)

/-- The entry e is no terminal. -/
def Late (ν e : ℕ) : Prop := ∀ r, P2138.placeIn (P2138.kindsOf ν) 6 r ≠ none → r < e

/-- The part number t of M parts of the piece k has the mark q. -/
def Marked (v : View) (M k t : ℕ) (q : Mark) : Prop := match q.2 with
  | none => P2046.Within (v.2.2 (k,(t : ℚ)/M,((t : ℚ)+1)/M)) q.1
  | some ((u₀,u₁),e,B) => Late v.1 e ∧ ∃ r, P2138.placeIn (P2138.kindsOf v.1) 1 r = some k ∧ u₀ < (t : ℚ)/M ∧ ((t : ℚ)+1)/M < u₁ ∧
      (∃ u, u₀ < u ∧ ¬ Before v r e u) ∧ (∃ u, u < u₁ ∧ Before v r e u) ∧
      ∀ u u' : ℚ, u₀ < u → u < u' → u' < u₁ → (¬ Before v r e u' → P2046.Within (v.2.2 (k,u₀,u)) q.1) ∧
        (Before v r e u → P2046.Within (v.2.2 (k,u',u₁)) B)

/-- The hint is right, with balls of radius at most 1/(4(n+1)). -/
structure Fits (n : ℕ) (h : Hint) (v : View) : Prop where
  parts : 0 < h.2.1
  ends : Late v.1 h.1
  full : ∀ k κ d, (P2138.kindsOf v.1)[k]? = some (some (κ,d)) → Long κ → ∀ t < h.2.1, ∃ q, ((k,t),q) ∈ h.2.2
  kind : ∀ a ∈ h.2.2, a.1.2 < h.2.1 ∧ ∃ κ d, (P2138.kindsOf v.1)[a.1.1]? = some (some (κ,d)) ∧ Long κ
  good : ∀ a ∈ h.2.2, Marked v h.2.1 a.1.1 a.1.2 a.2 ∧ ∀ B ∈ a.2.balls, 0 < B.2.2 ∧ (4 * B.2.2 : ℝ) ≤ 1 / (n + 1)

/-! ### The rule -/

/-- The cell l belongs to the part number t of M parts of a row of L cells. -/
def InPart (M t L l : ℕ) : Prop := ⌊((((t : ℚ)/M : ℚ)) : ℝ) * L⌋₊ ≤ l ∧ l < ⌊((((t : ℚ)+1)/M : ℚ) : ℝ) * L⌋₊

/-- The ball which the mark q of the piece k gives to the cell l. -/
def Gives (S : Scene) (k l : ℕ) (q : Mark) (B : RationalBall) : Prop := match q.2 with
  | none => B = q.1
  | some (_,e,B') => ∃ m, CutBy S k e m ∧ ((l < m ∧ B = q.1) ∨ (m < l ∧ B = B'))

/-- The entries of the rule, read in a scene. -/
def Ruled (S : Scene) (h : Hint) (a : ℕ × ℕ) (B : RationalBall) : Prop :=
  ∃ l t q, ((a.1,t),q) ∈ h.2.2 ∧ At S a.1 a.2 l ∧ InPart h.2.1 t (count S a.1) l ∧ Gives S a.1 l q B

/-- Places of a scene: finitely many. -/
def spots (S : Scene) : List (ℕ × ℕ) :=
  (List.range (S.code.groups.getD S.block.val []).length).flatMap fun k => (List.range (((S.piece k).map fun p => (P1856.rawSides p).length).getD 0)).map fun n => (k,n)

def ruleIn (S : Scene) (h : Hint) : List Entry :=
  (spots S).flatMap fun a => (h.2.2.flatMap fun q => q.2.balls).filterMap fun B => if Ruled S h a B then some (a,P2046.grow B) else none

/-- The rule: any good scene with the data stands for the actual one. -/
def ruleOf (h : Hint) (d : Data) : List Entry := if H : ∃ S, Good S ∧ S.data = d then ruleIn H.choose h else []

end CriticalFK.P2047
