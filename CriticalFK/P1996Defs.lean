import CriticalFK.P1996Repair
import CriticalFK.P1823Defs
import CriticalFK.P1991Frame

/-! P1996: notions for the places of twins. One surface is read as follows (`Read`): every sweep of the block is a passage of one caller between two times and its
parts are the parts of the time interval; every terminal is a remaining cell; the entries are the children of the sweeps in the order of their perimeters, and the terminals with their children. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P701 P1621 P1622 P598 P1998

/-- The cells which a cuts off strictly between s and t. -/
def span (v : SurfaceInput) (a : S12.Address) (s t : ℝ≥0) : Set ST1.Sphere :=
  closure (⋃ i ∈ {i | ∃ k τ, BornAt v a i k τ ∧ s < τ ∧ τ < t}, core .marks v (kid a i))

/-- The time at the fraction u of the interval from s to t. -/
def cutTime (s t : ℝ≥0) (u : ℚ) : ℝ≥0 := s + Real.toNNReal u * (t - s)

/-- Address and two times of a piece (a terminal has one time, the first). -/
abbrev Spot := S12.Address × ℝ≥0 × ℝ≥0

def IsSpan (v : SurfaceInput) (l : Spot) : Prop := ∃ p, nodeAt v l.1 = some p ∧ l.2.1 < l.2.2 ∧ (l.2.2 : ℝ≥0∞) < lifeOf p
def IsRest (v : SurfaceInput) (l : Spot) : Prop := ∃ p, nodeAt v l.1 = some p ∧ (l.2.1 : ℝ≥0∞) < lifeOf p
def HasRim (v : SurfaceInput) (a : S12.Address) : Prop := ∃ p, nodeAt v a = some p ∧ 0 < perimOf p

/-- Children of a caller which are cut off after s, or between s and t. -/
def kidsAfter (v : SurfaceInput) (l : Spot) : Set S12.Address := {d | ∃ i k τ, d = kid l.1 i ∧ BornAt v l.1 i k τ ∧ l.2.1 < τ}
def kidsIn (v : SurfaceInput) (l : Spot) : Set S12.Address := {d | ∃ i k τ, d = kid l.1 i ∧ BornAt v l.1 i k τ ∧ l.2.1 < τ ∧ τ < l.2.2}

/-- Exactly n perimeters of callers in D are larger than the one of d. -/
def HasRank (v : SurfaceInput) (D : Set S12.Address) (d : S12.Address) (n : ℕ) : Prop :=
  d ∈ D ∧ ∃ p, nodeAt v d = some p ∧ {π : ℝ | ∃ d' ∈ D, ∃ q, nodeAt v d' = some q ∧ perimOf q = π ∧ perimOf p < π}.encard = n

/-- The cell at e below the caller of rank n in D (empty if there is none). -/
def ranked (v : SurfaceInput) (D : Set S12.Address) (n : ℕ) (e : S12.Address) : Set ST1.Sphere :=
  ⋃ d ∈ {d | HasRank v D d n}, core .marks v (below' d e)

/-- Kind of the piece k of a block (1 sweep, 2 bridge, 3 face, 4 chunk, 5 central, 6 terminal). -/
def kindAt (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) : Option ℕ := (P1823.pieceRequest c b k).map requestKind

/-- Place in the group of the terminal number i of the layout. -/
def terminalAt (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : Option ℕ :=
  ((compiledLayout c b).terminals[i]?).map fun r => (c.groups.getD b.val []).idxOf r

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The finite pieces belong to the spots (one sample, all sizes from some size on). -/
structure Located (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (l : ℕ → Spot) : Prop where
  caller : ∀ k, kindAt c b k = some 1 ∨ kindAt c b k = some 6 → ∀ᶠ j in atTop, ∃ p, blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k = some p ∧
    mosaicCaller (x.primary.finite j z.1) p.request.address = finiteCaller (x.primary.finite j z.1) (l k).1
  sweep : ∀ k, kindAt c b k = some 1 → IsSpan (surfaceInput x z.1) (l k) ∧ ∀ u w : ℚ, max u 0 < min w 1 →
    P1823.FollowsWindow x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,u,w))) (l k).1
      (cutTime (l k).2.1 (l k).2.2 u) (cutTime (l k).2.1 (l k).2.2 (min w 1))
  terminal : ∀ k, kindAt c b k = some 6 → IsRest (surfaceInput x z.1) (l k) ∧ HasRim (surfaceInput x z.1) (l k).1 ∧
    P1823.FollowsRest x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) (l k).1 (l k).2.1

/-- The limit of the refined piece q. -/
def limitOf (F : PartText) (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (q : RefineCode) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks x z.1 j '' refinedCell F c b (x.primary.finite j z.1) (x.primary.scale j) z.2 q

/-- What the entries of a block show. -/
structure EntriesAt (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (l : ℕ → Spot) : Prop where
  root : ∀ i k, terminalAt c b i = some k → kindAt c b k = some 6 ∧ limitOf MosaicPiece.part x c b z (.inl (i,[])) = rest .marks (surfaceInput x z.1) (l k).1 (l k).2.1
  below : ∀ i k, terminalAt c b i = some k → ∀ n e, limitOf MosaicPiece.part x c b z (.inl (i,n :: e)) = ranked (surfaceInput x z.1) (kidsAfter (surfaceInput x z.1) (l k)) n e
  swept : ∀ i, (compiledLayout c b).terminals.length ≤ i → ∀ e, limitOf MosaicPiece.part x c b z (.inl (i,e)) =
    ranked (surfaceInput x z.1) (⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k)) (i - (compiledLayout c b).terminals.length) e

/-- What one surface shows of a block. -/
structure Read (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (l : ℕ → Spot) : Prop where
  sweep : ∀ k, kindAt c b k = some 1 → IsSpan (surfaceInput x z.1) (l k) ∧ ∀ u w : ℚ, max u 0 < min w 1 →
    limitOf MosaicPiece.part x c b z (.inr (k,u,w)) = span (surfaceInput x z.1) (l k).1 (cutTime (l k).2.1 (l k).2.2 u) (cutTime (l k).2.1 (l k).2.2 (min w 1))
  terminal : ∀ k, kindAt c b k = some 6 → IsRest (surfaceInput x z.1) (l k) ∧ HasRim (surfaceInput x z.1) (l k).1 ∧ limitOf MosaicPiece.part x c b z (.inr (k,0,1)) = rest .marks (surfaceInput x z.1) (l k).1 (l k).2.1
  entries : EntriesAt x c b z l

/-- z lies in the event of the chart c. -/
def Charted (x : RawSurfaceData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : Prop := z ∈ ⋃ bound, stableChartEvent x.primary c bound

theorem pieceSet_limit (F : PartText) (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (r : ℕ) :
    pieceSet F x c b z r = limitOf F x c b z (refineCode r) := rfl
end

/-- The piece k of the block is a whole ring: a face, or a slice from the start to the end. -/
def WholeRing (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) : Prop :=
  match P1823.pieceRequest c b k with
  | some (.face _ _) | some (.chunk _ _ .start .stop) | some (.central .start .stop) => True
  | _ => False
end CriticalFK.P1996
