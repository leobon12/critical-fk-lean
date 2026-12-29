import CriticalFK.P1192Repair

/-! P1192: the limit data of one entry (`EntryFrame`), and what it means that the entry data, the
starts of the pieces and the labels of the pools converge along keys. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1192
open I01 P564

/-! ### Labels of the pools -/

/-- The labels of all pools, by the address of the caller at which the pool was born, and the
directions of the loops at all entries of the cut. -/
abbrev World := (S12.Address → ℕ → ℝ) × (Option ℕ × ℕ → Bool)

/-- Place of a slot on the old rim of a caller, as a point of [0,1); no slot gives 0. -/
def rimPlace {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) (o : Option ℕ) : ℝ :=
  (o.map fun t => (d.originalRim.idxOf t : ℝ) / d.originalRim.length).getD 0

def labelIn {k : ℕ} (y : FiniteSample k) (i : ℕ)
    (o : Option (FanCaller (ST1.representative y.1.1))) : ℝ :=
  (o.map fun d => rimPlace d (d.targetAt y i)).getD 0

/-- Label number i of the pool born at address a, as a point of [0,1) on the old rim, counted from the
source. Absent callers and labels give 0. -/
def poolLabel (x : PalmSample) (a : S12.Address) (i : ℕ) : ℝ :=
  labelIn x.2.1 i (mosaicCaller x a)

/-- What is read at one entry: mode and perimeter. -/
abbrev EntryRead := PalmSample → ℝ → MosaicMarks → EntryMode × Option ℕ

/-- Mode and perimeter of an entry of the cut. -/
def cutRead (c : FiniteChartCode) (b : Option (Fin c.blocks)) (i : ℕ) : EntryRead := fun x P m =>
  (signedMode (cutSign c x P m b i) (((cutEntry c x P m b i).map (callerMode x.2.1)).getD freshMode),
    (cutEntry c x P m b i).map (·.disk.filling.1))

/-- The direction which is read at an entry: block number (none: outside of the blocks) and rank.
Every positive disk has its own loop, so these are independent coins. -/
def entryCoin (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : Option ℕ × ℕ) : Bool :=
  match k.1 with
  | none => (cutRead c none k.2 x P m).1.2.1.2
  | some b => if h : b < c.blocks then (cutRead c (some ⟨b,h⟩) k.2 x P m).1.2.1.2 else false

def world (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : World :=
  (poolLabel x, entryCoin c x P m)

/-- Only the pools of the set A; the other labels are put to 0. -/
def World.only (A : Set S12.Address) (w : World) : World :=
  (fun a k => if a ∈ A then w.1 a k else 0, w.2)

/-- Callers which a request of the chart names, with all their ancestors. -/
def chartCallers (c : FiniteChartCode) : Set S12.Address :=
  {a | ∃ r ∈ mosaicRequests c.key.requests, a <+: r.address}

/-! ### Limit data of one disk -/

/-- Limit data of one disk which is entered: signs; perimeter over P; the pool, the arc (lo,hi) of the
old rim which lies on the boundary, the place `start` where it begins there (from the active slot,
in units of the perimeter), and `slope`, the quotient of the two perimeters. The direction is
the coin number `coin`. -/
structure EntryFrame where
  present : Bool
  fresh : Bool
  positive : Bool
  coin : Option ℕ × ℕ
  size : ℝ
  pool : S12.Address
  lo : ℝ
  hi : ℝ
  start : ℝ
  slope : ℝ

def EntryFrame.place (g : EntryFrame) (u : ℝ) : ℝ :=
  if g.lo < u ∧ u < g.hi then g.start + g.slope * (u - g.lo) else 1

def EntryFrame.stop (g : EntryFrame) : ℝ := g.start + g.slope * (g.hi - g.lo)

def EntryFrame.signs (g : EntryFrame) (u : Option ℕ × ℕ → Bool) : Bool × Bool := (g.positive, u g.coin)

/-- The order of the labels, read from their places. -/
def orderOf (l : ℕ → Unit ⊕ ℝ) : ℕ → Unit ⊕ ℕ := fun n =>
  match l n.unpair.1, l n.unpair.2 with
  | .inr a, .inr b => .inr (if a ≤ b then 0 else 1)
  | _, _ => .inl ()

def EntryFrame.labels (g : EntryFrame) (w : World) : ℕ → Unit ⊕ ℝ := fun k =>
  if g.present = true ∧ g.fresh = false then .inr (g.place (w.1 g.pool k)) else .inl ()

/-- The mode of the entry in the limit, as a function of the labels of the pools. -/
def EntryFrame.mode (g : EntryFrame) (w : World) : EntryMode :=
  if g.present then (g.fresh,g.signs w.2,g.labels w,orderOf (g.labels w)) else freshMode

def EntryFrame.scaled (g : EntryFrame) : Unit ⊕ ℝ := if g.present then .inr g.size else .inl ()

/-- Ends of the arc of the labels; (1,0) if there are no labels. -/
def EntryFrame.ends (g : EntryFrame) : ℝ × ℝ :=
  if g.present = true ∧ g.fresh = false then (g.start,g.stop) else (1,0)

/-- The arc is a nondegenerate one on both boundaries. -/
def EntryFrame.Arc (g : EntryFrame) : Prop :=
  0 ≤ g.lo ∧ g.lo < g.hi ∧ g.hi ≤ 1 ∧ 0 ≤ g.start ∧ 0 < g.slope ∧ g.stop ≤ 1

section Limits
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ)
  (s : ChartScales)

/-- Along every sequence of valid keys whose scales converge to s, the event has conditional
probability tending to 1. -/
def Surely (A : ℕ → Ω × MosaicMarks → Prop) : Prop :=
  ∀ κ, AlongKeys p c bound s κ →
    Tendsto (fun j => givenKey p c bound j (κ j) {z | ¬ A j z}) atTop (𝓝 0)

/-- The caller a is named by the chart, starts afresh, and its perimeter is of order P. -/
def PoolLives (a : S12.Address) : Prop :=
  a ∈ chartCallers c ∧ ∃ δ : ℝ, 0 < δ ∧ Surely p c bound s fun j z =>
    ∃ d, mosaicCaller (p.finite j z.1) a = some d ∧ d.fresh = true ∧
      δ * p.scale j ≤ d.disk.filling.1

/-- The marked labels (the targets which the key contains) stay away from the ends of the arc. -/
def Margin (g : EntryFrame) : Prop :=
  ∀ k, (g.pool,k+1) ∈ c.key.marks → ∃ ε : ℝ, 0 < ε ∧ Surely p c bound s fun j z =>
    ε ≤ |poolLabel (p.finite j z.1) g.pool k - g.lo| ∧
      ε ≤ |poolLabel (p.finite j z.1) g.pool k - g.hi|

/-- Good limit data of a disk with labels. -/
def GoodArc (g : EntryFrame) : Prop :=
  g.Arc ∧ PoolLives p c bound s g.pool ∧ Margin p c bound s g

/-- Good limit data of an entry: positive perimeter, and a good arc unless it is fresh. -/
def GoodEntry (g : EntryFrame) : Prop :=
  g.present = true → 0 < g.size ∧ (g.fresh = false → GoodArc p c bound s g)

/-! ### Convergence of the data of one entry -/

/-- Two labels are close, and both or none of them are outside of the disk (label exactly 1). -/
def LabelNear (ε : ℝ) : Unit ⊕ ℝ → Unit ⊕ ℝ → Prop
  | .inl _, .inl _ => True
  | .inr a, .inr b => |a - b| < ε ∧ a ≤ 1 ∧ (a = 1 ↔ b = 1)
  | _, _ => False

def SizeNear (ε : ℝ) : Unit ⊕ ℝ → Unit ⊕ ℝ → Prop
  | .inl _, .inl _ => True
  | .inr a, .inr b => |a - b| < ε
  | _, _ => False

/-- Mode, perimeter and arc of one entry are ε-close to their limit; only the first K labels are
tested, and only those which are not close to an end of the arc on the old rim. Nothing is said about
the direction, and `g.coin` does not occur. -/
def EntryNear (ε : ℝ) (K : ℕ) (P : ℝ) (w : World) (e : EntryMode × Option ℕ)
    (g : EntryFrame) : Prop :=
  e.1.1 = (g.mode w).1 ∧ (e.1.2.1.1 = (g.mode w).2.1.1 ∧ (g.present = false → e.1.2.1.2 = false)) ∧
  (∀ k < K, ε ≤ |w.1 g.pool k - g.lo| → ε ≤ |w.1 g.pool k - g.hi| →
    LabelNear ε (e.1.2.2.1 k) ((g.mode w).2.2.1 k)) ∧
  SizeNear ε (scaledSize P e.2) g.scaled ∧
  |(fixedExtra e.1).2.1 - g.ends.1| < ε ∧ |(fixedExtra e.1).2.2 - g.ends.2| < ε

def EntryLimit (R : EntryRead) (g : EntryFrame) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, Surely p c bound s fun j z =>
    EntryNear ε K (p.scale j) (world c (p.finite j z.1) (p.scale j) z.2) (R (p.finite j z.1) (p.scale j) z.2) g

/-! ### Convergence of the state at the start or the end of a piece -/

/-- A caller together with the boundary of the disk where it stands, from the active slot on. -/
abbrev PointRead := (x : PalmSample) → ℝ → MosaicMarks →
  Option (FanCaller (ST1.representative x.2.1.1.1) × List ℕ)

/-- The state is ε-close to g: sign of the caller, perimeter; the pool is the one born at the address
`g.pool`; the eligible old slots, except possibly the active one, form one arc in the order of the old
rim, with the ends of g. -/
def PointNear (ε P : ℝ) (x : PalmSample)
    (v : FanCaller (ST1.representative x.2.1.1.1) × List ℕ) (g : EntryFrame) : Prop :=
  v.1.fresh = g.fresh ∧ v.1.positive = g.positive ∧
  |(v.2.length : ℝ) / P - g.size| < ε ∧
  (∃ d, mosaicCaller x g.pool = some d ∧ d.fresh = true ∧ d.poolKey = v.1.poolKey ∧
    d.originalRim = v.1.originalRim) ∧
  ∃ lo n st : ℕ, lo + n ≤ v.1.originalRim.length ∧ st + n ≤ v.2.length ∧
    (∀ i a, 0 < i → v.2[i]? = some a → (a ∈ v.1.eligible ↔ st ≤ i ∧ i < st + n)) ∧
    (∀ i a, i < n → v.2[st + i]? = some a → v.1.originalRim.idxOf a = lo + i) ∧
    |(lo : ℝ) / v.1.originalRim.length - g.lo| < ε ∧
    |((lo + n : ℕ) : ℝ) / v.1.originalRim.length - g.hi| < ε ∧
    |(st : ℝ) / v.2.length - g.start| < ε ∧
    |(v.1.originalRim.length : ℝ) / v.2.length - g.slope| < ε

/-- Convergence of a state to good limit data. -/
def PointLimit (R : PointRead) (g : EntryFrame) : Prop :=
  0 < g.size ∧ GoodArc p c bound s g ∧ ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z =>
    ∃ v, R (p.finite j z.1) (p.scale j) z.2 = some v ∧
      PointNear ε (p.scale j) (p.finite j z.1) v g

def PointConverges (R : PointRead) : Prop := ∃ g, PointLimit p c bound s R g

end Limits

/-! ### The readers -/

def pointed {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) : List ℕ :=
  z.disk.boundary.rotate (z.disk.boundary.idxOf z.frame.active)

/-- State before piece number t. -/
def beforePoint (c : FiniteChartCode) (t : ℕ) : PointRead := fun x P m => do
  let q ← (finiteMosaicPieces x P c.key.requests m)[t]?
  let d ← mosaicCaller x q.request.address
  let z ← q.before
  some (d,pointed z)

/-- State after piece number t. -/
def afterPoint (c : FiniteChartCode) (t : ℕ) : PointRead := fun x P m => do
  let q ← (finiteMosaicPieces x P c.key.requests m)[t]?
  let d ← mosaicCaller x q.request.address
  let z ← q.after
  some (d,pointed z)

/-- State at the birth of a caller. -/
def birthPoint (a : S12.Address) : PointRead := fun x _ _ => do
  let d ← mosaicCaller x a
  some (d,d.disk.boundary.rotate d.sourceIndex)

/-- The caller which the jump of piece number t gives birth to. -/
def childCaller (c : FiniteChartCode) (t : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let q ← (finiteMosaicPieces x P c.key.requests m)[t]?
  let d ← mosaicCaller x q.request.address
  let e ← q.events.head?
  some (detachedCaller x.2.1 d e)

/-- Mode and perimeter of the terminal number t. -/
def terminalRead (c : FiniteChartCode) (t : ℕ) : EntryRead := fun x P m =>
  let q := (finiteMosaicPieces x P c.key.requests m)[t]?
  let d := q.bind (terminalEntry x)
  (signedMode (q.bind (terminalSign x)) ((d.map (callerMode x.2.1)).getD freshMode),
    d.map (·.disk.filling.1))

def requestAt (c : FiniteChartCode) (t : ℕ) : Option MosaicRequest :=
  (mosaicRequests c.key.requests)[t]?

/-- The two sides of every ring which a sweep exposes are equal up to P^(3/4). -/
def SweepsBalanced (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ q ∈ finiteMosaicPieces x P c.key.requests m, q.request.isSweep = true → ∀ e ∈ q.events,
    ∀ side runs, e.step = F14.Step.face side runs →
      |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

end CriticalFK.P1192
