import CriticalFK.P1995Rel
import CriticalFK.P866Defs
import CriticalFK.P1752Ring

/-! P1995: the notions of the plan for `P1995.WiredTwins`. x is a surface with a good chart (c,b) at the point (ω,u); y is a surface with a linked input.
* `Below m`: all callers and jumps which the chart names have tree addresses below m.
* `Exact`: a list of requests h' for y, with ranks l' and seeds w₀, cuts y into EXACTLY the same pieces, seen through the similarity. One such cut exists for almost every pair, but the seeds of the cuts
  outside of the block have no density there (the clocks of the two surfaces may be singular to each other in the balls). Its addresses name the children of one caller with ONE cutoff.
* So only the marks of the block (`blockMarks`) are taken from w₀, the others are fresh and near w₀ (`mix`): then the chart settles on a code with the same interfaces and the same rows (`Settled`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1995
open I01 P701 P1621 P1622 P598 P1998

/-! Requests of the same form. -/

def SameTime : MosaicTime → MosaicTime → Prop
  | .mark _ _ k, .mark _ _ k' => k = k'
  | .start, .start | .stop, .stop => True
  | .beforeJump i, .beforeJump i' | .afterJump i, .afterJump i' => i = i'
  | _, _ => False

def SameRequest : MosaicRequest → MosaicRequest → Prop
  | .fresh _, .fresh _ | .bridge _ _, .bridge _ _ | .face _ _, .face _ _ => True
  | .sweep _ t s, .sweep _ t' s' | .chunk _ _ t s, .chunk _ _ t' s' | .central t s, .central t' s' => SameTime t t' ∧ SameTime s s'
  | .terminal _ t, .terminal _ t' => SameTime t t'
  | _, _ => False

/-- Two lists of requests which differ only by addresses, cutoffs and bands; the addresses have the same incidences and colours. -/
structure SameForm (q q' : MosaicRequests) : Prop where
  length : q'.length = q.length
  form : ∀ (i : ℕ) (r r' : MosaicRequest), q[i]? = some r → q'[i]? = some r' → SameRequest r r' ∧ addressBlue r'.address = addressBlue r.address ∧ r'.address.length = r.address.length
  names : ∀ (i j : ℕ) (r s r' s' : MosaicRequest), q[i]? = some r → q[j]? = some s → q'[i]? = some r' → q'[j]? = some s' → ∀ n ≤ r.address.length, ∀ l ≤ s.address.length,
    (r'.address.take n = s'.address.take l ↔ r.address.take n = s.address.take l)

/-! Limits of the pieces of a list of requests, in the chart `marks`; the list need not be a chart. -/
section Limits
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)

/-- Cell of the piece number i. -/
def pieceAt (h : ℕ) (p : Ω × MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks x p.1 j '' (((finiteMosaicPieces (x.primary.finite j p.1) (x.primary.scale j) h p.2)[i]?).map (·.cell)).getD ∅
/-- Disk cut off by the jump number i. -/
def jumpAt (h : ℕ) (p : Ω × MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks x p.1 j '' ((((finiteMosaicPieces (x.primary.finite j p.1) (x.primary.scale j) h p.2)[i]?).bind (·.events.head?)).map (·.child.cell)).getD ∅
/-- Disk of the caller at a mosaic address. -/
def callerAt (ω : Ω) (A : S12.Address) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks x ω j '' ((mosaicCaller (x.primary.finite j ω) A).map (·.disk.cell)).getD ∅
end Limits

/-! Mosaic addresses in the tree of an input. -/

/-- Child number i of the caller a is the one selected by sign, cutoff (a length) and chronological rank. -/
def Picks (v : SurfaceInput) (a : S12.Address) (face : Bool) (cut : ℝ) (rank i : ℕ) : Prop :=
  let Big := fun (i : ℕ) (τ : ℝ≥0) => ∃ k c, BornAt v a i k τ ∧ nodeAt v (kid a i) = some c ∧ c.2.1 = face ∧ cut < perimOf c
  ∃ τ, Big i τ ∧ {i' | ∃ τ' < τ, Big i' τ'}.encard = rank

def Follows (v : SurfaceInput) (unit : ℝ) : S12.Address → S12.Address → S12.Address → Prop
  | a, [], b => b = a
  | a, i :: tail, b => ∃ face, ∃ κ : ℚ, ∃ rank n, Encodable.decode (α := Bool × ℚ × ℕ) i = some (face,κ,rank) ∧ 0 < κ ∧
      Picks v a face (κ * unit) rank n ∧ Follows v unit (kid a n) tail b

/-- The mosaic address A (`mosaicCaller`) names the caller at the tree address b. Cutoffs in addresses count in units of the perimeter of the blue root. -/
def TreeName (v : SurfaceInput) (A b : S12.Address) : Prop :=
  let unit := ((nodeAt v []).map perimOf).getD 0
  match A with
  | [] => b = []
  | 0 :: tail => Follows v unit [0] tail b
  | (i+1) :: tail => Follows v unit [] (i :: tail) b

def jumpOf : MosaicRequest → Option (Bool × ℚ)
  | .bridge _ ε => some (false,ε)
  | .face _ ε | .chunk _ ε _ _ => some (true,ε)
  | _ => none

/-- All callers and jumps which the requests q name have tree addresses with numbers below m. -/
def Below (m : ℕ) (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) : Prop :=
  ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → (∀ n ≤ r.address.length, ∃ b, TreeName v (r.address.take n) b ∧ Encodable.encode b < m) ∧
    ∀ face ε, jumpOf r = some (face,ε) → ∃ b n, TreeName v r.address b ∧ Picks v b face ε (u.2[i]?.getD 0) n ∧ Encodable.encode (kid b n) < m

/-! The two cuts. -/

/-- Numbers of the neutral marks which cut the pieces of the block. -/
def blockMarks (e : LocalChartType) : Set ℕ :=
  {k | ∃ i ∈ e.1.groups.getD e.2.val [], ∃ r, (mosaicRequests e.1.key.requests)[i]? = some r ∧ ∃ lo hi, MosaicTime.mark lo hi k ∈ r.times}

/-- The marks with numbers in K from f, everything else from w. -/
def mix (K : Set ℕ) (f w : Seeds) : Seeds := fun key => if key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K then f key else w key

section Twins
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The requests h' with ranks l' and seeds w cut y at ω' into the pieces of the chart e of x at p, seen through w ↦ z + a w. -/
structure Exact (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (e : LocalChartType) (p : Ω × MosaicMarks) (ω' : Ω') (h' : ℕ) (l' : List ℕ) (w : Seeds) : Prop where
  form : SameForm (mosaicRequests e.1.key.requests) (mosaicRequests h')
  shape : marksHaveShape (mosaicRequests h') (w,l')
  bands : ∀ r ∈ mosaicRequests h', ∀ t ∈ r.times, t.Interior (w,l')
  cube : ∀ key, w key ∈ Ioo (0 : ℝ) 1
  pieces : ∀ i, pieceAt y h' (ω',(w,l')) i = affineSphere z a ⁻¹' pieceAt x e.1.key.requests p i
  jumps : ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests e.1.key.requests)[i]? = some r → r.isJump = true → jumpAt y h' (ω',(w,l')) i = affineSphere z a ⁻¹' jumpAt x e.1.key.requests p i
  callers : ∀ (i : ℕ) (r r' : MosaicRequest), (mosaicRequests e.1.key.requests)[i]? = some r → (mosaicRequests h')[i]? = some r' → ∀ n ≤ r.address.length,
    callerAt y ω' (r'.address.take n) = affineSphere z a ⁻¹' callerAt x p.1 (r.address.take n)
  /-- One cutoff in the names of all children of one caller: `P1629.NormalQ.cut` for h'. -/
  cut : ∃ κ : S12.Address → ℚ, (∀ n, 0 < κ n) ∧ ∀ n s, P865.Occurs (mosaicRequests h') (P873.child n s) → ∃ f ρ, s = P865.kid f (κ n) ρ
  /-- No slice of a ring has a number which is the code of the address of an earlier terminal. -/
  free : ∀ (i j : ℕ) (a : S12.Address) (t : MosaicTime) (r : MosaicRequest), (mosaicRequests h')[i]? = some (.terminal a t) → (mosaicRequests h')[j]? = some r → P1752.isCut r = true → i < j → Encodable.encode a ≠ j

/-- `P866.SameWalk` for two codes with requests of the same form: order of the operations of every caller, order of the slices of every ring, sides, mothers, freshness. -/
structure TwinWalk (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (c' : FiniteChartCode) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks) : Prop where
  order : ∀ (i i' : ℕ) (r r' : MosaicRequest), (P866.reqs c)[i]? = some r → (P866.reqs c)[i']? = some r' → P866.moves r = true → P866.moves r' = true → r.address = r'.address →
    (P866.firstStep c x P m i ≤ P866.firstStep c x P m i' ↔ P866.firstStep c' x' P' m' i ≤ P866.firstStep c' x' P' m' i')
  ring : ∀ (i i' : ℕ) (r r' : MosaicRequest), (P866.reqs c)[i]? = some r → (P866.reqs c)[i']? = some r' → r.isChunk = true → r'.isChunk = true → P866.moves r = P866.moves r' → r.address = r'.address →
    P866.firstStep c x P m i = P866.firstStep c x P m i' → P866.firstStep c' x' P' m' i = P866.firstStep c' x' P' m' i' ∧
      (P866.sliceStart c x P m i ≤ P866.sliceStart c x P m i' ↔ P866.sliceStart c' x' P' m' i ≤ P866.sliceStart c' x' P' m' i')
  side : ∀ (i : ℕ) (r : MosaicRequest), (P866.reqs c)[i]? = some r → r.isJump = true → (P866.jumpEvent c x P m i).map (·.step.side) = (P866.jumpEvent c' x' P' m' i).map (·.step.side)
  born : ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s s' : MosaicRequest) (n : ℕ), (P866.reqs c)[i]? = some r → r.isJump = true → (P866.reqs c)[j]? = some s → (P866.reqs c')[j]? = some s' → n ≤ s.address.length →
    (P866.Born c x P m i (s.address.take n) ↔ P866.Born c' x' P' m' i (s'.address.take n))
  fresh : ∀ (j : ℕ) (s s' : MosaicRequest) (n : ℕ), (P866.reqs c)[j]? = some s → (P866.reqs c')[j]? = some s' → n ≤ s.address.length → P866.freshAt x (s.address.take n) = P866.freshAt x' (s'.address.take n)

/-- The code c' with the requests h' holds at p' from some size on; it has the groups, interfaces and rows of c, as many branches between any two interfaces, and the same walk. Only the signs and the order of the
integers of the branches may differ. -/
structure Settled (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (c : FiniteChartCode) (h' : ℕ) (c' : FiniteChartCode) (p : Ω × MosaicMarks) (p' : Ω' × MosaicMarks) : Prop where
  requests : c'.key.requests = h'
  groups : c'.groups = c.groups
  ports : c'.ports = c.ports
  rows : c'.rows = c.rows
  branches : c'.transports.map List.length = c.transports.map List.length
  stable : ∃ bound, p' ∈ stableChartEvent y.primary c' bound
  walk : ∀ᶠ j in atTop, TwinWalk c (x.primary.finite j p.1) (x.primary.scale j) p.2 c' (y.primary.finite j p'.1) (y.primary.scale j) p'.2

end Twins

/-! Quantifiers. -/

/-- A statement about two surfaces, the similarity, K, W, a chart type, a set G of good points of x, the level m and a coupling Γ of the samples. -/
abbrev LinkTopic := ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω → RawSurfaceData Ω' → ℂ → ℂ → Set ℂ → Window →
  LocalChartType → Set (Ω × MosaicMarks) → ℕ → Measure ((Ω × S10.WallSample) × (Ω' × S10.WallSample)) → Prop

/-- For all data as in `TwinsBy`, and every coupling of the samples whose inputs are linked up to m. -/
def OnLinks (S : LinkTopic) : Prop :=
  ForPairs fun x y _ _ t => ∀ (z a : ℂ) (Z : Finset ℂ), a ≠ 0 → ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), MeasurableSet G → (∀ p ∈ G, Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) →
  ∀ ρ, 0 < ρ → (∀ s ∈ Z, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) →
  ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, RootedLink t z a U W Z ρ m (fieldInput x r.1) (fieldInput y r.2)) → S x y z a K W e G m Γ

/-- For almost every pair r and almost all marks u with a chart below m there: S holds for every exact cut of y. S speaks about the points of y outside of a set N, which will be a null set. -/
def AtExact {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (e : LocalChartType) (G : Set (Ω × MosaicMarks)) (m : ℕ)
    (Γ : Measure ((Ω × S10.WallSample) × (Ω' × S10.WallSample))) (S : Ω × MosaicMarks → Ω' → ℕ → List ℕ → Seeds → Prop) : Prop :=
  ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → Below m (surfaceInput x r.1.1) (mosaicRequests e.1.key.requests) u →
    ∀ h' l' w₀, Exact x y z a e (r.1.1,u) r.2.1 h' l' w₀ → S (r.1.1,u) r.2.1 h' l' w₀

/-- The point of y with the exact marks in the block and the seeds w elsewhere. -/
def mixed {Ω' : Type} (e : LocalChartType) (ω' : Ω') (l' : List ℕ) (w₀ w : Seeds) : Ω' × MosaicMarks := (ω',(mix (blockMarks e) w₀ w,l'))

end CriticalFK.P1995
