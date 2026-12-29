import CriticalFK.P1548Defs
import CriticalFK.P2068Sample
import CriticalFK.P1552Defs
import CriticalFK.P2112Reuse

/-! P1548: the words of the plan. A block is described by PARTS of the tree of the input: passages between two stops, remaining cells, jumps, arcs of rings. A part lives in the input with its
exploration (`Full`), no finite map and no mosaic address occurs; so parts of two inputs can be compared (`SamePart`), and a family of parts can be asked to be a piece of a mosaic (`Fits`).
`Reads`: request number n of a list, with ranks and seeds, asks for this part. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1548
open I01 P598
open P1995 (TreeName Picks jumpOf)
open P1996 (span)
open P2068 (ringPath leftOf)

/-! ### Parts -/

/-- End of a passage: the start of the caller, the birth of child number i, or the neutral mark number k at the time τ. -/
inductive Stop
  | start
  | jump (i : ℕ)
  | mark (k : ℕ) (τ : ℝ≥0)

/-- End of an arc of a ring: start or stop of the ring, or the neutral mark number k at the fraction φ of its length. -/
inductive Cut
  | start
  | stop
  | mark (k : ℕ) (φ : ℝ)

/-- Passage of a caller; what is left of a caller; a negative jump (child i of a); arc of the ring of the positive child i of a; arc of the central ring. -/
inductive Part
  | sweep (a : S12.Address) (e f : Stop)
  | rest (a : S12.Address) (e : Stop)
  | bridge (a : S12.Address) (i : ℕ)
  | slice (a : S12.Address) (i : ℕ) (e f : Cut)
  | central (e f : Cut)

/-- The stop e of the caller a is at the time t. A mark is not at a birth. -/
def Stop.At (v : SurfaceInput) (a : S12.Address) : Stop → ℝ≥0 → Prop
  | .start, t => t = 0
  | .jump i, t => ∃ k, BornAt v a i k t
  | .mark _ τ, t => t = τ ∧ 0 < τ ∧ ∀ i k, ¬ BornAt v a i k τ

def Cut.pos : Cut → ℝ
  | .start => 0
  | .stop => 1
  | .mark _ φ => φ

/-- A mark is not at an end of the ring. -/
def Cut.Inner : Cut → Prop
  | .mark _ φ => 0 < φ ∧ φ < 1
  | _ => True

def CutsOk (e f : Cut) : Prop := e.Inner ∧ f.Inner ∧ e.pos < f.pos

/-- The part exists. -/
def Proper (v : SurfaceInput) : Part → Prop
  | .sweep a e f => ∃ s t p, nodeAt v a = some p ∧ e.At v a s ∧ f.At v a t ∧ s < t ∧ (t : ℝ≥0∞) < lifeOf p
  | .rest a e => ∃ s p, nodeAt v a = some p ∧ e.At v a s ∧ (s : ℝ≥0∞) < lifeOf p ∧ 0 < perimOf p
  | .bridge a i => ∃ k τ c, BornAt v a i k τ ∧ nodeAt v (kid a i) = some c ∧ c.2.1 = false
  | .slice a i e f => (∃ k τ c, BornAt v a i k τ ∧ nodeAt v (kid a i) = some c ∧ c.2.1 = true) ∧ CutsOk e f
  | .central e f => CutsOk e f

/-- The caller of a part; the central ring has none. -/
def Part.home : Part → Option S12.Address
  | .sweep a _ _ | .rest a _ | .bridge a _ | .slice a _ _ _ => some a
  | .central _ _ => none

/-- The two-dimensional places of a part: the cells which are cut off, or what is left. Jumps and arcs have none. -/
def bulk (v : SurfaceInput) : Part → Set ST1.Sphere
  | .sweep a e f => {z | ∃ s t, e.At v a s ∧ f.At v a t ∧ z ∈ span v a s t}
  | .rest a e => {z | ∃ s, e.At v a s ∧ z ∈ P598.rest .marks v a s}
  | _ => ∅

/-- The place of the caller a at the time τ. -/
def turn (v : SurfaceInput) (a : S12.Address) (τ : ℝ≥0) : Set ST1.Sphere := ⋂ ε ∈ Ioi (0 : ℝ≥0), trunk .marks v a (τ - ε) (τ + ε)

/-- The arc of the ring over the positive address b between two fractions of its length, from the point where the rim was touched. For b = [] this is the central ring, from the root point on. -/
def arc (r : Full) (b : S12.Address) (φ ψ : ℝ) : Set ST1.Sphere :=
  {y | ∃ V, P1552.Tour r V ∧ y ∈ ringPath r.2 (V b).caller (V b).touch (leftOf r.1.1 b) '' Icc φ ψ}

/-- The closed set which a piece shows. -/
def body (r : Full) : Part → Set ST1.Sphere
  | .sweep a e f => bulk r.1.1 (.sweep a e f)
  | .rest a e => bulk r.1.1 (.rest a e)
  | .bridge a i => {z | ∃ k τ, BornAt r.1.1 a i k τ ∧ z ∈ turn r.1.1 a τ}
  | .slice a i e f => arc r (kid a i) e.pos f.pos
  | .central e f => arc r [] e.pos f.pos

/-! ### Families of parts -/

/-- P works on the caller a at the time τ. -/
def WorksAt (v : SurfaceInput) : Part → S12.Address → ℝ≥0 → Prop
  | .sweep b e f, a, τ => a = b ∧ ∃ s t, e.At v a s ∧ f.At v a t ∧ s < τ ∧ τ < t
  | .rest b e, a, τ => a = b ∧ ∃ s, e.At v a s ∧ s < τ
  | _, _, _ => False

/-- P happens at the time τ of the caller a, in a itself or behind the child which a loses then. -/
def Happens (v : SurfaceInput) (P : Part) (a : S12.Address) (τ : ℝ≥0) : Prop :=
  WorksAt v P a τ ∨ (∃ i k, BornAt v a i k τ ∧ (P = .bridge a i ∨ ∃ e f, P = .slice a i e f)) ∨
    ∃ i k b c, BornAt v a i k τ ∧ P.home = some b ∧ b = below' (kid a i) c

/-- P is the arc between e and f of the ring over b. -/
def ArcOf (P : Part) (b : S12.Address) (e f : Cut) : Prop := (∃ a i, P = .slice a i e f ∧ b = kid a i) ∨ (P = .central e f ∧ b = [])

/-- Two parts do nothing twice. -/
def Apart (v : SurfaceInput) (P Q : Part) : Prop :=
  (∀ a τ, WorksAt v P a τ → ¬ Happens v Q a τ) ∧ (∀ a τ, WorksAt v Q a τ → ¬ Happens v P a τ) ∧ (∀ a i, P = .bridge a i → Q ≠ .bridge a i) ∧
    ∀ b e f e' f', ArcOf P b e f → ArcOf Q b e' f' → f.pos ≤ e'.pos ∨ f'.pos ≤ e.pos

/-- The mark number k is used on the axis x at the position φ. Axes: (0,a,0) clock of a, (1,b,0) ring over b. -/
def Part.Uses (P : Part) (k : ℕ) (x : ℕ × S12.Address) (φ : ℝ) : Prop :=
  match P with
  | .sweep a e f => ∃ τ : ℝ≥0, (e = .mark k τ ∨ f = .mark k τ) ∧ x = (0,a) ∧ φ = τ
  | .rest a e => ∃ τ : ℝ≥0, e = .mark k τ ∧ x = (0,a) ∧ φ = τ
  | .bridge _ _ => False
  | .slice a i e f => (e = .mark k φ ∨ f = .mark k φ) ∧ x = (1,kid a i)
  | .central e f => (e = .mark k φ ∨ f = .mark k φ) ∧ x = (1,[])

/-- Numbers of the marks of a family. -/
def tags (π : List Part) : Set ℕ := {k | ∃ P ∈ π, ∃ x φ, P.Uses k x φ}

/-- The address d lies behind the ring over b, on its inner side. For the central ring this is the red side. -/
def Behind (b d : S12.Address) : Prop := if b = [] then ∃ c, d = 0 :: c else ∃ c, d = b ++ c

/-- **The family π can be a part of a mosaic** of the input. `room`: something is left. `loose`: every gap between the arcs of π on one ring has, seen from inside, a point which π leaves free; so the slices with which the gap
is filled can be absorbed (`P1629.Free`). The red root [0] has no ring of its own: its rim is the central ring, seen from inside, b = []. -/
structure Fits (r : Full) (π : List Part) : Prop where
  proper : ∀ P ∈ π, Proper r.1.1 P
  apart : π.Pairwise (Apart r.1.1)
  marks : ∀ P ∈ π, ∀ Q ∈ π, ∀ k x φ k' x' φ', P.Uses k x φ → Q.Uses k' x' φ' → (k = k' ↔ x = x' ∧ φ = φ')
  room : ∃ O : Set ST1.Sphere, IsOpen O ∧ O.Nonempty ∧ ∀ P ∈ π, Disjoint O (bulk r.1.1 P)
  loose : ∀ b, (b = [] ∨ P1823.SignAt r.1.1.1 b ∧ b ≠ [0]) → ∀ φ ψ : ℝ, 0 ≤ φ → φ < ψ → ψ ≤ 1 → (φ = 0 ∨ ∃ P ∈ π, ∃ e f, ArcOf P b e f ∧ f.pos = φ) → (ψ = 1 ∨ ∃ P ∈ π, ∃ e f, ArcOf P b e f ∧ e.pos = ψ) →
    (∀ P ∈ π, ∀ e f, ArcOf P b e f → ψ ≤ e.pos ∨ f.pos ≤ φ) → ∃ y ∈ arc r b φ ψ, ∀ P ∈ π, (∃ d, P.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 P

/-! ### The same part of two inputs -/

def SameStop : Stop → Stop → Prop
  | .start, .start => True
  | .jump _, .jump _ => True
  | .mark k _, .mark k' _ => k = k'
  | _, _ => False

def SameCut : Cut → Cut → Prop
  | .start, .start => True
  | .stop, .stop => True
  | .mark k _, .mark k' _ => k = k'
  | _, _ => False

/-- The two arcs are the same, run through by length in the same direction. -/
def SameArc (r r' : Full) (b b' : S12.Address) (e f e' f' : Cut) : Prop :=
  SameCut e e' ∧ SameCut f f' ∧ ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ 1 →
    arc r b (e.pos + u * (f.pos - e.pos)) (e.pos + w * (f.pos - e.pos)) = arc r' b' (e'.pos + u * (f'.pos - e'.pos)) (e'.pos + w * (f'.pos - e'.pos))

/-- The children i of a and i' of a' are born on the same side at the same point, and look alike in W. -/
def SameBirth (W : Set ℂ) (v : SurfaceInput) (a : S12.Address) (i : ℕ) (v' : SurfaceInput) (a' : S12.Address) (i' : ℕ) : Prop :=
  ∃ k τ τ', BornAt v a i k τ ∧ BornAt v' a' i' k τ' ∧ KidMatch .marks W v (kid a i) v' (kid a' i')

/-- P in r is P' in r', seen in W. The point where a ring was found need not lie in W; it does if the arc begins or ends there. -/
def SamePart (W : Set ℂ) (r r' : Full) : Part → Part → Prop
  | .sweep a e f, .sweep a' e' f' => SameStop e e' ∧ SameStop f f' ∧ ∃ s t s', e.At r.1.1 a s ∧ f.At r.1.1 a t ∧ s < t ∧ e'.At r'.1.1 a' s' ∧ f'.At r'.1.1 a' (s' + (t - s)) ∧
      SamePassage .marks W r.1.1 a s t r'.1.1 a' s'
  | .rest a e, .rest a' e' => SameStop e e' ∧ ∃ s s', e.At r.1.1 a s ∧ e'.At r'.1.1 a' s' ∧ SameEnd .marks r.1.1 a s r'.1.1 a' s'
  | .bridge a i, .bridge a' i' => SameBirth W r.1.1 a i r'.1.1 a' i' ∧ body r (.bridge a i) = body r' (.bridge a' i')
  | .slice a i e f, .slice a' i' e' f' => (e = .start ∨ f = .stop → SameBirth W r.1.1 a i r'.1.1 a' i') ∧ (nodeAt r.1.1 (kid a i)).map signOf = (nodeAt r'.1.1 (kid a' i')).map signOf ∧
      core .marks r.1.1 (kid a i) ∩ pt '' W = core .marks r'.1.1 (kid a' i') ∩ pt '' W ∧ SameArc r r' (kid a i) (kid a' i') e f e' f'
  | .central e f, .central e' f' => SameArc r r' [] [] e f e' f'
  | _, _ => False

/-! ### Requests which ask for a part -/

/-- Request number j is the jump of the caller A (tree address a) to its child i. -/
def ReadsJump (v : SurfaceInput) (q : MosaicRequests) (l : List ℕ) (A a : S12.Address) (j i : ℕ) : Prop :=
  ∃ r face ε, q[j]? = some r ∧ r.address = A ∧ jumpOf r = some (face,ε) ∧ Picks v a face ε (l[j]?.getD 0) i

/-- The time t of a request, as the begin of a part: after a jump. -/
def ReadsFrom (v : SurfaceInput) (q : MosaicRequests) (m : MosaicMarks) (A a : S12.Address) : MosaicTime → Stop → Prop
  | .start, .start => True
  | .afterJump j, .jump i => ReadsJump v q m.2 A a j i
  | .mark lo hi k, .mark k' τ => k = k' ∧ lo < hi ∧ mosaicTime m (.mark lo hi k) = τ
  | _, _ => False

/-- The same as the end of a part: before a jump. -/
def ReadsTo (v : SurfaceInput) (q : MosaicRequests) (m : MosaicMarks) (A a : S12.Address) : MosaicTime → Stop → Prop
  | .beforeJump j, .jump i => ReadsJump v q m.2 A a j i
  | .mark lo hi k, .mark k' τ => k = k' ∧ lo < hi ∧ mosaicTime m (.mark lo hi k) = τ
  | _, _ => False

def ReadsCut (m : MosaicMarks) : MosaicTime → Cut → Prop
  | .start, .start => True
  | .stop, .stop => True
  | .mark lo hi k, .mark k' φ => k = k' ∧ lo < hi ∧ mosaicTime m (.mark lo hi k) = φ
  | _, _ => False

/-- Request number n of q, with the marks m, asks for the part P of the input v. -/
def Reads (v : SurfaceInput) (q : MosaicRequests) (m : MosaicMarks) (n : ℕ) : Part → Prop
  | .sweep a e f => ∃ A t t', q[n]? = some (.sweep A t t') ∧ TreeName v A a ∧ ReadsFrom v q m A a t e ∧ ReadsTo v q m A a t' f
  | .rest a e => ∃ A t, q[n]? = some (.terminal A t) ∧ TreeName v A a ∧ ReadsFrom v q m A a t e
  | .bridge a i => ∃ A ε, q[n]? = some (.bridge A ε) ∧ TreeName v A a ∧ Picks v a false ε (m.2[n]?.getD 0) i
  | .slice a i e f => ∃ A ε t t', q[n]? = some (.chunk A ε t t') ∧ TreeName v A a ∧ Picks v a true ε (m.2[n]?.getD 0) i ∧ ReadsCut m t e ∧ ReadsCut m t' f
  | .central e f => ∃ t t', q[n]? = some (.central t t') ∧ ReadsCut m t e ∧ ReadsCut m t' f

/-- The requests with the numbers in J ask for the parts of π, in this order. -/
def ReadsAll (v : SurfaceInput) (h : ℕ) (m : MosaicMarks) (J : List ℕ) (π : List Part) : Prop := List.Forall₂ (Reads v (mosaicRequests h) m) J π

/-! ### Tilings -/

/-- The birth of the child i of a at the time τ happens in P, or it lies behind a caller which was cut off while P worked. -/
def CoversBirth (v : SurfaceInput) (P : Part) (a : S12.Address) (τ : ℝ≥0) : Prop :=
  Happens v P a τ ∨ ∃ a₀ i k σ c, BornAt v a₀ i k σ ∧ WorksAt v P a₀ σ ∧ a = below' (kid a₀ i) c

/-- π and ρ together are a finite cut of the whole surface; ρ is new, and its slices can be absorbed. -/
structure Tiling (r : Full) (π ρ : List Part) : Prop where
  proper : ∀ P ∈ ρ, Proper r.1.1 P
  apart : (π ++ ρ).Pairwise (Apart r.1.1)
  marks : ∀ P ∈ π ++ ρ, ∀ Q ∈ π ++ ρ, ∀ k x φ k' x' φ', P.Uses k x φ → Q.Uses k' x' φ' → (k = k' ↔ x = x' ∧ φ = φ')
  births : ∀ a i k τ, BornAt r.1.1 a i k τ → ∃ P ∈ π ++ ρ, CoversBirth r.1.1 P a τ
  /-- A jump at which a passage stops, or behind which something is cut, is cut itself. -/
  jumps : ∀ a i, ((∃ P ∈ π ++ ρ, ∃ e, P = .sweep a e (.jump i) ∨ (∃ f, P = .sweep a (.jump i) f) ∨ P = .rest a (.jump i)) ∨ ∃ P ∈ π ++ ρ, ∃ c, P.home = some (below' (kid a i) c)) →
    ∃ P ∈ π ++ ρ, P = .bridge a i ∨ ∃ e f, P = .slice a i e f
  rings : ∀ b, (b = [] ∨ ∃ P ∈ π ++ ρ, ∃ e f, ArcOf P b e f) → ∀ φ ∈ Icc (0 : ℝ) 1, ∃ P ∈ π ++ ρ, ∃ e f, ArcOf P b e f ∧ e.pos ≤ φ ∧ φ ≤ f.pos
  loose : ∀ P ∈ ρ, ∀ b e f, ArcOf P b e f → ∃ y ∈ arc r b e.pos f.pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q

/-- Passages and negative jumps of a caller stand before its terminal. -/
def Late (q : MosaicRequests) : Prop :=
  ∀ (i j : ℕ) (a : S12.Address) (t : MosaicTime) (r : MosaicRequest), q[i]? = some (.terminal a t) → q[j]? = some r → r.address = a → r.isChunk = false → j ≤ i

/-- The numbers of a block: no number twice, and slices in their order in the list (`I01.compiledLayout` numbers the slices of a block by their place in the list). -/
def Line (h : ℕ) (J : List ℕ) : Prop :=
  J.Pairwise fun i j => i ≠ j ∧ ∀ q q', (mosaicRequests h)[i]? = some q → (mosaicRequests h)[j]? = some q' → q.isChunk = true → q'.isChunk = true → i < j

theorem Line.of_lt {h : ℕ} {J : List ℕ} (H : J.Pairwise (· < ·)) : Line h J := H.imp fun h => ⟨h.ne,fun _ _ _ _ _ _ => h⟩

/-- The list h with the marks u cuts the input into a tiling; the requests with the numbers in J ask for π. Nothing finite occurs here. -/
structure Tiles (r : Full) (h : ℕ) (u : MosaicMarks) (J : List ℕ) (π : List Part) : Prop where
  shape : marksHaveShape (mosaicRequests h) u
  bands : ∀ q ∈ mosaicRequests h, ∀ t ∈ q.times, t.Interior u
  normal : P1629.NormalQ (mosaicRequests h)
  block : ReadsAll r.1.1 h u J π
  others : ∃ ρ J', Tiling r π ρ ∧ (J ++ J').Perm (List.range (mosaicRequests h).length) ∧ ReadsAll r.1.1 h u J' ρ
  /-- One name for each caller. -/
  names : ∀ q ∈ mosaicRequests h, ∀ q' ∈ mosaicRequests h, ∀ i ≤ q.address.length, ∀ j ≤ q'.address.length, ∀ b,
    TreeName r.1.1 (q.address.take i) b → TreeName r.1.1 (q'.address.take j) b → q.address.take i = q'.address.take j
  /-- No slice of a ring has a number which is the code of the address of an earlier terminal. -/
  free : CriticalFK.P2112.Free (mosaicRequests h)
  /-- No passage and no negative jump of a caller stands behind its terminal in the list. -/
  late : Late (mosaicRequests h)

/-! ### Charts -/

section Charts
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)

/-- The closed disk behind the ring of the request number i; for the central ring the red side. -/
def behind (h : ℕ) (z : Ω × MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  match (mosaicRequests h)[i]? with
  | some (.central _ _) => P1995.callerAt x z.1 [0]
  | _ => P1995.jumpAt x h z i

/-- Every slice of a ring which is not in J has a point which the pieces of J behind the ring leave free. -/
def Airy (h : ℕ) (J : List ℕ) (z : Ω × MosaicMarks) : Prop :=
  ∀ i q, (mosaicRequests h)[i]? = some q → q.isChunk = true → i ∉ J →
    ∃ y ∈ P1995.pieceAt x h z i, ∀ k ∈ J, P1995.pieceAt x h z k ⊆ behind x h z i → y ∉ P1995.pieceAt x h z k

/-- J are the pieces which meet a finite union of open balls which contains K. -/
def Round (K : Set ℂ) (h : ℕ) (J : List ℕ) (z : Ω × MosaicMarks) : Prop :=
  ∃ n, pt '' K ⊆ ballUnion n ∧ ∀ i, i ∈ J ↔ i < (mosaicRequests h).length ∧ (P1995.pieceAt x h z i ∩ ballUnion n).Nonempty

/-- One block, in the order of the requests, in normal form. -/
def Tidy (c : FiniteChartCode) (J : List ℕ) : Prop := P1629.Normal c ∧ c.blocks = 1 ∧ c.groups = [J] ∧ Line c.key.requests J

/-- The charts which are used. -/
def Nice (K : Set ℂ) (q : LocalChartType) (z : Ω × MosaicMarks) : Prop :=
  ∃ J, Tidy q.1 J ∧ Airy x q.1.key.requests J z ∧ Round x K q.1.key.requests J z

/-- A chart which stays, with a piece outside of the block. -/
def Stands (q : LocalChartType) (z : Ω × MosaicMarks) : Prop := q.1.Separable ∧ (∃ bound, z ∈ stableChartEvent x.primary q.1 bound) ∧ q.1.HasReservoir

end Charts

end CriticalFK.P1548
