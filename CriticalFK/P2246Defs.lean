import CriticalFK.P2247Defs
import CriticalFK.P2052One

/-! P2246: the notions of the proof of `P2052.Gap3`. A pair of labels v, w which follow each other on a rim has a CORNER, the point of the
drawing in which v ends and w begins. The proof stays at this one point, so no distance is added up along the induction. A corner is BORN at a door of a piece (survivor, child, or root disk),
and from there it lives until one of its two labels is used up. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P2246
open I01 P1856 P2051 P2052 P2247

/-- The point in which the base of the triangle of t begins, seen from this triangle. -/
def org (S : Scene) (t : Fl S) : ST1.Sphere := S.real.placement (sideOrigin S.map (.inr (S03.triangleOf S.map t)))

/-- w is the neighbour of v in the direction d on the rim l. -/
def Next (d : Bool) (l : List ℕ) (v w : ℕ) : Prop := if d then Cyc l v w else Cyc l w v

/-- The corner between the label of t and its neighbour, the label of u, in the direction d: the point in which the second one of the two begins. -/
def corner (S : Scene) (d : Bool) (t u : Fl S) : ST1.Sphere := if d then org S u else org S t

/-- The rim which the piece E leaves behind: c = false the survivor (for the central ring the blue root disk), c = true the child of a jump (the red root disk). -/
def rear (S : Scene) (E : ℕ) (c : Bool) : List ℕ := ((S.piece E).bind fun p => match p.request with
  | .central _ _ => (embeddedCut (markedLoop S.real.sample)).map fun q => (if c then q.2 else q.1).boundary
  | _ => if c then p.events.head?.map (·.child.boundary) else p.after.map (·.disk.boundary)).getD []

def Central (S : Scene) (E : ℕ) : Prop := ∃ t u, request S E = some (.central t u)
def Sweep (S : Scene) (E : ℕ) : Prop := ∃ a t u, request S E = some (.sweep a t u)
def Bridge (S : Scene) (E : ℕ) : Prop := ∃ a ε, request S E = some (.bridge a ε)
/-- A designated ring or a slice of it. -/
def Ring (S : Scene) (E : ℕ) : Prop := (∃ a ε, request S E = some (.face a ε)) ∨ ∃ a ε t u, request S E = some (.chunk a ε t u)

/-- The piece E leaves the rim `rear S E c`. -/
def Door (S : Scene) (E : ℕ) (c : Bool) : Prop := (Sweep S E ∧ c = false) ∨ Bridge S E ∨ Ring S E ∨ Central S E

/-- A piece with a triangle, or a bridge. Such a piece does not lie inside of another one. -/
def Solid (S : Scene) (k : ℕ) : Prop := Live S k ∨ Bridge S k

/-- E worked before k. -/
def Prior (S : Scene) (E k : ℕ) : Prop := Central S E ∨ (Elder S E k ∧ Solid S E)

/-- The jump F uses up the label v at its step (the active slot, or the partner of a bridge). -/
def Takes (S : Scene) (F v : ℕ) : Prop := (Bridge S F ∨ Ring S F) ∧ ∃ y p, (v,p) ∈ port S F false y

/-- The piece F uses up the label v. -/
def Uses (S : Scene) (F v : ℕ) : Prop := (∃ y n, Slot S F y n v) ∨ Takes S F v

/-- Everything near P lies in Z. -/
def Room (Z : Set ℂ) (P : ST1.Sphere) (r : ℝ) : Prop := ∀ x, dist x P ≤ r → x ∈ pt '' Z

/-- A slot of the piece D near P is not filled alike. -/
def BadAt (S S' : Scene) (η : ℝ) (P : ST1.Sphere) (D : ℕ) : Prop :=
  ∃ (y e : ℕ) (b : Spot), (Fill S D y e b ∨ Fill S' D y e b) ∧ Within S P b (10 * η) ∧ ¬ Same S S' D y e

/-- A slot of a piece older than k, near P, is not filled alike. -/
def Worse (S S' : Scene) (η : ℝ) (P : ST1.Sphere) (k : ℕ) : Prop := ∃ D, Elder S D k ∧ BadAt S S' η P D

/-- Two places with their flags in both scenes. -/
structure Two (S S' : Scene) (a a' : Spot) (t u : Fl S) (t' u' : Fl S') : Prop where
  one : S.flag a = some t
  two : S.flag a' = some u
  one' : S'.flag a = some t'
  two' : S'.flag a' = some u'

/-- The corner P on the frontier of k is the same in S', or an older piece differs near P. -/
def Corners (S S' : Scene) (η : ℝ) (P : ST1.Sphere) (k : ℕ) : Prop := ∀ (d : Bool) (a a' : Spot) (t u : Fl S) (t' u' : Fl S'), Two S S' a a' t u t' u' →
  corner S d t u = P → Beside S k d (label S t) (label S u) → label S' t' ∈ front S' k →
  Beside S' k d (label S' t') (label S' u') ∨ Worse S S' η P k

/-- E is the slice at which the pair is born: it holds one of the two triangles, or both labels are older (then the ring has one slice only). -/
def Here (S : Scene) (E : ℕ) (a a' : Spot) (v w : ℕ) : Prop := Ring S E → a.1 = E ∨ a'.1 = E ∨ (v ∈ front S E ∧ w ∈ front S E)

/-- What the piece E does to the corners: a corner P which is new at its door c is there in S' too, or a slot of E or of an older piece differs near P. -/
def Passes (S S' : Scene) (η : ℝ) (P : ST1.Sphere) (E : ℕ) (c : Bool) : Prop := ∀ (d : Bool) (a a' : Spot) (t u : Fl S) (t' u' : Fl S'), Two S S' a a' t u t' u' →
  corner S d t u = P → Next d (rear S E c) (label S t) (label S u) → (¬ Central S E → ¬ Beside S E d (label S t) (label S u)) → Here S E a a' (label S t) (label S u) →
  Next d (rear S' E c) (label S' t') (label S' u') ∨ BadAt S S' η P E ∨ Worse S S' η P E

/-- `Passes` for the pieces of one kind. -/
def Kind (K : Scene → ℕ → Prop) : Prop := Base → ∀ (S S' : Scene) (η : ℝ) (Z : Set ℂ) (N : ℕ), 0 ≤ η → Pair S S' η Z N → Closed S Z → Closed S' Z →
  ∀ (P : ST1.Sphere) (E : ℕ) (c : Bool), Room Z P (20 * η) → K S E → Door S E c → (¬ Central S E → Corners S S' η P E) → Passes S S' η P E c

/-- What is asked of one scene. -/
structure Sound (S : Scene) (η : ℝ) (Z : Set ℂ) : Prop where
  pos : 0 ≤ η
  fit : S.Fit
  live : AllLive S
  covers : S.Covers Z
  fine : S.Fine η
  closed : Closed S Z
end CriticalFK.P2246
