import CriticalFK.P878Split

/-! P878: the explicit columns of sweep ends and fresh sources, read from ONE realized
sample, and the vectors at the tip of a polygon. Definitions only. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P878
open I01

/-- The unit vector of a coordinate key; zero if the chart does not have this key. -/
def keyVec (c : FiniteChartCode) (κ : S12.CoordinateKey) :
    IntVec c.key.schema.first.length := fun l => if c.key.schema.first[l] = κ then 1 else 0

def sourceKey (a : S12.Address) : S12.CoordinateKey := .freshMark (Encodable.encode a) 0

/-- Sweep ends and fresh sources. Targets, chunks and bridges are not tip keys. -/
def IsTip : S12.CoordinateKey → Prop
  | .sweepLeft _ | .sweepRight _ => True
  | .freshMark _ j => j = 0
  | _ => False

section Sample
variable (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)

/-- The label lies on the left side (the target included) before and after the piece; it may
be the active slot afterwards. -/
def PersistsLeft {x : PalmSample} (p : MosaicPiece x) (n : ℕ) : Prop :=
  ∃ z w, p.before = some z ∧ p.after = some w ∧ (n ∈ z.frame.left ∨ n = z.frame.target) ∧
    (n ∈ w.frame.left ∨ n = w.frame.target ∨ n = w.frame.active)

def PersistsRight {x : PalmSample} (p : MosaicPiece x) (n : ℕ) : Prop :=
  ∃ z w, p.before = some z ∧ p.after = some w ∧ n ∈ z.frame.right ∧
    (n ∈ w.frame.right ∨ n = w.frame.active)

/-- One label which is matched on the r-th branch of a transport. -/
def BranchLabel (s t : BoundaryPort) (rev : Bool) (r n : ℕ) : Prop :=
  ∃ a b, (n,a) ∈ chartInterface x P h m s ∧ (n,b) ∈ chartInterface x P h m t ∧
    chartTransport x P h m s t rev r = some ((b : ℤ) - (if rev then -1 else 1) * (a : ℤ))

/-- Pieces `i`, `i'` are chunks of the same exposed ring, `i'` directly after `i` in the
order of the ring word. In a right ring the base numbers decrease along the word. -/
def Adjacent (i i' : ℕ) : Prop :=
  ∃ p p', mosaicPieceAt x P h m i = some p ∧ mosaicPieceAt x P h m i' = some p' ∧
    (∃ a ε t u ε' t' u', p.request = .chunk a ε t u ∧ p'.request = .chunk a ε' t' u') ∧
    p.first = p'.first ∧ ∃ e ∈ p.events, ∃ side runs, e.step = .face side runs ∧
      if side = .left then p.outerStop = p'.outerStart else p'.outerStop = p.outerStart

end Sample

section Code
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

def outerVec (i : ℕ) : IntVec c.key.schema.first.length :=
  keyVec c (.outer (chunkRank (mosaicRequests c.key.requests) i))
def leftVec (i : ℕ) : IntVec c.key.schema.first.length :=
  keyVec c (.sweepLeft (sweepRank (mosaicRequests c.key.requests) i))
def rightVec (i : ℕ) : IntVec c.key.schema.first.length :=
  keyVec c (.sweepRight (sweepRank (mosaicRequests c.key.requests) i))

/-- Columns of a terminal size: every sweep of the same caller adds its two changes. -/
def TerminalColumns (t : ℕ) (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) : Prop :=
  ∀ q, mosaicPieceAt x P c.key.requests m t = some q →
    (∀ i p, mosaicPieceAt x P c.key.requests m i = some p → p.request.isSweep = true →
      φ (leftVec c i) = (if p.request.address = q.request.address then 1 else 0) ∧
      φ (rightVec c i) = (if p.request.address = q.request.address then 1 else 0)) ∧
    (∀ a, (a,0) ∈ c.key.marks → φ (keyVec c (sourceKey a)) = 0) ∧
    ∀ i i', Adjacent x P c.key.requests m i i' → φ (outerVec c i - outerVec c i') = 0

/-- Columns of a transport row with label `n`. The distance from the tip, counted to the left,
grows with the left change of a sweep, falls with the right change, falls with the source
index, and grows with the chunks between. `τ` is the sign of the consumer. -/
def TransportColumns (s t : BoundaryPort) (rev : Bool) (r : ℕ)
    (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) : Prop :=
  ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∃ n, BranchLabel x P c.key.requests m s t rev r n ∧
    (∀ i p, mosaicPieceAt x P c.key.requests m i = some p → p.request.isSweep = true →
      φ (leftVec c i) = (if PersistsLeft p n then τ else 0) ∧
      φ (rightVec c i) = (if PersistsRight p n then -τ else 0)) ∧
    (∀ a, (a,0) ∈ c.key.marks → φ (keyVec c (sourceKey a)) =
      if ∃ d, mosaicCaller x a = some d ∧ n ∈ d.disk.boundary then -τ else 0) ∧
    ∀ i i', Adjacent x P c.key.requests m i i' → φ (outerVec c i - outerVec c i') =
      if s.1 = i' then (if s.2.2 = 0 then τ else -τ) else 0

def RowColumns (q : SlotRowQuery) (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) : Prop :=
  match q with
  | .outer j => ∀ κ, φ (keyVec c κ) = if κ = .outer j then 1 else 0
  | .left j => ∀ κ, φ (keyVec c κ) = if κ = .sweepLeft j then 1 else 0
  | .right j => ∀ κ, φ (keyVec c κ) = if κ = .sweepRight j then 1 else 0
  | .terminal t => TerminalColumns c x P m t φ
  | .transport s t rev r | .threshold s t rev r => TransportColumns c x P m s t rev r φ

/-- A block matrix with the columns which the sample prescribes. -/
def ColumnsAt (N : IntVec c.key.schema.first.length →ₗ[ℤ]
    ((b : Fin c.blocks) → IntVec (c.dim b))) : Prop :=
  ∀ b (i : Fin (c.dim b)), RowColumns c x P m c.rows[b][i]
    ((LinearMap.proj i).comp ((LinearMap.proj b).comp N))

/-- Retained pieces of different blocks do not touch, not even with their stars. -/
def Apart : Prop :=
  ∀ (b b' i i' : ℕ) (p p' : MosaicPiece x), i ∈ c.groups[b]?.getD [] → i' ∈ c.groups[b']?.getD [] →
    mosaicPieceAt x P c.key.requests m i = some p →
    mosaicPieceAt x P c.key.requests m i' = some p' →
    ((p.cell ∪ p.star) ∩ (p'.cell ∪ p'.star)).Nonempty → b = b'

def IsNext (q : MosaicRequest) : Prop := q.isSweep = true ∨ ∃ a t, q = .terminal a t

/-- The next piece of the same caller begins where piece `p` ends. -/
def Follows {x : PalmSample} (p q : MosaicPiece x) : Prop :=
  q.request.address = p.request.address ∧ q.first = p.last ∧
    (IsNext q.request ∨ q.request.isJump = true)

/-- The schedule of a generic complete mosaic. (1) A sweep is followed by a piece of its
caller, (2) a designated jump by sweeps or terminals only, and there is one. (3) Every
explored caller begins with a sweep. (4) The child of a designated jump has requests of its
own. (5) The chunks of a ring leave no gap. (6) No row ends at a fresh disk which is kept
whole: its source index is not a coordinate, so the row would not compile. -/
def Scheduled : Prop :=
  let ps := finiteMosaicPieces x P c.key.requests m
  (∀ p ∈ ps, p.request.isSweep = true → ∃ q ∈ ps, Follows p q) ∧
  (∀ p ∈ ps, p.request.isJump = true → (∃ q ∈ ps, Follows p q) ∧
    ∀ q ∈ ps, Follows p q → IsNext q.request) ∧
  (∀ a, ((a,0) ∈ c.key.marks ∨ ∃ r ∈ mosaicRequests c.key.requests, r.address = a ∧
      (r.isSweep = true ∨ r.isJump = true ∨ ∃ t, t ≠ .start ∧ r = .terminal a t)) →
    ∃ p ∈ ps, p.request.isSweep = true ∧ p.request.address = a ∧ p.first = 0) ∧
  (∀ p ∈ ps, p.request.isJump = true → ∀ d, mosaicCaller x p.request.address = some d →
    ∀ e ∈ p.events, ∃ q ∈ ps, (IsNext q.request ∨ q.request.isJump = true) ∧
      q.request.address.length = p.request.address.length + 1 ∧
      mosaicCaller x q.request.address = some (detachedCaller x.2.1 d e)) ∧
  (∀ i p, ps[i]? = some p → (∃ a ε t u, p.request = .chunk a ε t u) →
    ∀ e ∈ p.events, ∀ side runs, e.step = .face side runs →
      ((if side = .left then p.outerStart = 0 else p.outerStop = runs.length) ∨
        ∃ i', Adjacent x P c.key.requests m i' i) ∧
      ((if side = .left then p.outerStop = runs.length else p.outerStart = 0) ∨
        ∃ i', Adjacent x P c.key.requests m i i')) ∧
  ∀ b : Fin c.blocks, ∀ s t rev r, SlotRowQuery.transport s t rev r ∈ c.rows[b] →
    ∀ p a, ps[t.1]? = some p → p.request = .terminal a .start →
      ∀ d, mosaicCaller x a = some d → d.fresh = false

/-- Chronological order of the tip keys: depth of the caller, then its steps. -/
def keyTime : S12.CoordinateKey → ℕ ×ₗ ℕ
  | .sweepLeft j | .sweepRight j =>
      ((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j).map fun p =>
        toLex (p.request.address.length+1, 2*p.last)).getD (toLex (0,0))
  | .freshMark a _ => toLex (((Encodable.decode (α := S12.Address) a).getD []).length+1, 0)
  | _ => toLex (0,0)

/-- The unit of `κ`, corrected by later tip units and by differences of adjacent chunks, has
an image in one block. The matrix is any matrix with the columns of the sample. -/
def TipVector (κ : S12.CoordinateKey) : Prop :=
  ∃ u ∈ Submodule.span ℤ {v | ∃ κ', IsTip κ' ∧ keyTime c x P m κ < keyTime c x P m κ' ∧
      v = keyVec c κ'},
    ∃ o ∈ Submodule.span ℤ {v | ∃ i i', Adjacent x P c.key.requests m i i' ∧
      v = outerVec c i - outerVec c i'},
      ∀ N, ColumnsAt c x P m N → SinglePatch (N (keyVec c κ + u + o))

end Code

section Limit
variable {Ω : Type} [MeasurableSpace Ω]

/-- The points on which the law of a compiled chart sits. -/
def Supported (p : PrimaryData Ω) {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere)
    (c : FiniteChartCode) (bound : ℕ) (z : Ω × MosaicMarks) : Prop :=
  c.Compilable ∧ z ∈ stableChartEvent p c bound ∧ RetainedChart p buffers c z

/-- One affine form of the coordinates gives the row at all large sizes, and it has the
columns which the samples prescribe. -/
def RowHistory (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks)
    (q : SlotRowQuery) : Prop :=
  ∃ (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) (ψ : IntVec c.key.schema.chunks →ₗ[ℤ] ℤ)
    (k : ℤ), ∀ᶠ j in atTop,
      let y := chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2
      slotRowValue c.key (p.finite j z.1) (p.scale j) z.2 q = some (φ y.Y + ψ y.e + k) ∧
      RowColumns c (p.finite j z.1) (p.scale j) z.2 q φ

end Limit
end CriticalFK.P878
