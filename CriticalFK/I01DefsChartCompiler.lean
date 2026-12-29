import CriticalFK.I01DefsSlotChart
import CriticalFK.I01DefsRetention

/-! The symbolic compiler is selected by a finite semantic specification.
No lattice estimate, probability bound or conditional law occurs in that
specification. Unsupported chart codes have an explicit zero-row fallback. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Only order, coincidences and fixed-lift signs are recorded. Integer
transport values themselves never become constants of the chart key. -/
def transportSignature (a b : List (ℕ × ℕ)) (rev : Bool) : List (ℕ × ℤ) :=
  let v := transportValues a b rev
  v.map fun z => ((v.filter (· < z)).length, Int.sign z)

/-- Boundary endpoint coincidences and order among the finitely many named
ports. Interior occurrences are not enumerated into this discrete signature. -/
def portSignature (boundaries : List (List ℕ)) : List (List (Option ℕ)) :=
  let ends := (boundaries.flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup
  boundaries.map fun a =>
    let named := a.filter (· ∈ ends)
    ends.map fun z => if z ∈ named then some (named.idxOf z) else none

/-- A countable chart type records request syntax, patch ownership and branch
order. Rows are derived below from this type and actual boundary branches. -/
structure FiniteChartCode where
  key : SlotChartKey
  groups : List (List ℕ)
  ports : List (List (Option ℕ))
  transports : List (List (ℕ × ℤ))
  rows : List (List SlotRowQuery)
  deriving Countable

instance : Encodable FiniteChartCode := Encodable.ofCountable _

abbrev FiniteChartCode.blocks (c : FiniteChartCode) := c.rows.length
abbrev FiniteChartCode.dim (c : FiniteChartCode) (b : Fin c.blocks) := c.rows[b].length

/-- The local retained size and endpoint rows keep their owner's keys. -/
def pieceRows (h i : ℕ) : List SlotRowQuery :=
  match (mosaicRequests h)[i]? with
  | some q =>
    (if q.isChunk then [.outer (chunkRank (mosaicRequests h) i)] else []) ++
    (if q.isSweep then [.left (sweepRank (mosaicRequests h) i),
      .right (sweepRank (mosaicRequests h) i)] else []) ++
    (if retainedTerminal h i then [.terminal i] else [])
  | none => []

/-- At most two interfaces of each kind belong to one piece. -/
def piecePorts (i : ℕ) (output : Bool) : List BoundaryPort := [(i,output,0),(i,output,1)]

def chartPorts (h : ℕ) (output : Bool) : List BoundaryPort :=
  (List.range (mosaicRequests h).length).flatMap fun i => piecePorts i output

/-- Choose the orientation with fewer constant transport branches, with a
fixed nonreversed tie rule. Enumerating both orientations would create one
spurious row per slot even on an unchanged boundary. -/
def transportReversed (a b : List (ℕ × ℕ)) : Bool :=
  decide ((transportValues a b true).length < (transportValues a b false).length)

/-- Interface rows of one patch: BOTH pieces are retained by the same patch, one
creates the common arc and the other consumes it. An arc shared with a piece of
another patch, or with an unretained piece, supplies no row; otherwise the same
integer would occur in two patches and the lattice could not split. -/
def transportRows (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (group : List ℕ) : List SlotRowQuery :=
  (group.flatMap (piecePorts · true)).flatMap fun s =>
    (group.flatMap (piecePorts · false)).flatMap fun t =>
      let rev := transportReversed (chartInterface x P h m s) (chartInterface x P h m t)
      (List.range (transportValues (chartInterface x P h m s)
        (chartInterface x P h m t) rev).length).flatMap fun r =>
          [.transport s t rev r, .threshold s t rev r]

def finiteChartCode (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (groups : List (List ℕ)) : FiniteChartCode where
  key := chartKey x h
  groups := groups
  ports := portSignature ((chartPorts h true ++ chartPorts h false).map
    fun q => (chartInterface x P h m q).map Prod.fst)
  transports := (chartPorts h true).flatMap fun s => (chartPorts h false).map fun t =>
    let rev := transportReversed (chartInterface x P h m s) (chartInterface x P h m t)
    transportSignature (chartInterface x P h m s) (chartInterface x P h m t) rev
  rows := groups.map fun g =>
    (g.flatMap (pieceRows h) ++ transportRows x P h m g).dedup

/-- The independent semantic relation. In particular a failed compilation
cannot make a numerically valid realization disappear from this relation. -/
def FiniteChartCode.Realized (c : FiniteChartCode) (x : PalmSample)
    (P : ℝ) (m : MosaicMarks) : Prop :=
  finiteMosaicAdmissible x P c.key.requests m ∧
  finiteChartCode x P c.key.requests m c.groups = c

/-- One affine expression must work on EVERY finite realization of the fixed
incidence/order type, not merely at the sample which selected that type. -/
def RowCompiles (c : FiniteChartCode) (q : SlotRowQuery)
    (e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks) : Prop :=
  ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
    slotRowValue c.key x P m q =
      some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e)

def compiledRow (c : FiniteChartCode) (q : SlotRowQuery) :
    S12.SlotExpression c.key.schema.first.length c.key.schema.chunks :=
  if h : ∃ e, RowCompiles c q e then h.choose else .unit 0

/-- The integer coordinates are independent: two affine expressions which agree
on every realization of the type are the same row. Without this clause a chart
with a redundant coordinate (a whole ring next to all its chunks) would have an
ambiguous matrix, and the choice in `compiledRow` would mean nothing. -/
def FiniteChartCode.Independent (c : FiniteChartCode) : Prop :=
  ∀ e e' : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks,
    (∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e =
        e'.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) →
    e.compile = e'.compile

def FiniteChartCode.Compilable (c : FiniteChartCode) : Prop :=
  c.Independent ∧
    ∀ b : Fin c.blocks, ∀ i : Fin (c.dim b), ∃ e, RowCompiles c c.rows[b][i] e

/-- On a compilable chart the matrix does not depend on the choice. -/
theorem compiledRow_unique (c : FiniteChartCode) (hc : c.Compilable) (q : SlotRowQuery)
    (e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks)
    (h : RowCompiles c q e) : (compiledRow c q).compile = e.compile := by
  refine hc.1 _ _ fun x P m hx => ?_
  have h₁ : RowCompiles c q (compiledRow c q) := by
    simp only [compiledRow, dif_pos (⟨e,h⟩ : ∃ e, RowCompiles c q e)]
    exact (⟨e,h⟩ : ∃ e, RowCompiles c q e).choose_spec
  exact Option.some.inj ((h₁ x P m hx).symm.trans (h x P m hx))

def FiniteChartCode.localChunks (c : FiniteChartCode) (b : Fin c.blocks) :
    Finset (Fin c.key.schema.chunks) :=
  Finset.univ.filter fun j => SlotRowQuery.outer j.val ∈ c.rows[b]

def compiledProgram (c : FiniteChartCode) :
    S12.ProjectionProgram c.key.schema.first.length c.key.schema.chunks c.blocks c.dim where
  row b i := compiledRow c c.rows[b][i]
  kind b i := c.rows[b][i].kind
  localColumns := c.localChunks
  complexity b := c.dim b + (c.localChunks b).card + (c.groups[b.val]?.getD []).length

def compiledLayout (c : FiniteChartCode) (b : Fin c.blocks) :
    ReferenceLayout c.key.schema.chunks where
  sweeps := (c.rows[b].filterMap fun q => match q with
    | .left i => some i | _ => none).dedup
  chunks := (List.finRange c.key.schema.chunks).filter (· ∈ c.localChunks b)
  terminals := (c.rows[b].filterMap fun q => match q with
    | .terminal i => some i | _ => none).dedup
  heads := (List.finRange c.key.schema.chunks).filter fun j => ∃ i u,
    (mosaicRequests c.key.requests)[i]? = some (.central .start u) ∧
      chunkRank (mosaicRequests c.key.requests) i = j.val

/-- The owner recipe now has no free fiber, row program, decoration or layout. -/
def chartReferenceRecipe (c : FiniteChartCode) (b : Fin c.blocks) :=
  localReferenceRecipe (compiledProgram c) b (compiledLayout c b)

def chartReferenceLaw (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :=
  S13.referenceExperiment (chartReferenceRecipe c b) P

/-- Patch ownership comes from the same whole-flag retention reader. -/
def retentionGroups {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) : List (List ℕ) :=
  (List.finRange B).map fun b => (List.range (mosaicRequests h).length).filter
    (fun i => (finiteRetention p buffers j ω h m).assignment i = some b)

def retainedChartCode {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) : FiniteChartCode :=
  finiteChartCode (p.finite j ω) (p.scale j) h m (retentionGroups p buffers j ω h m)

theorem compiledRow_correct (c : FiniteChartCode) (q : SlotRowQuery)
    (h : ∃ e, RowCompiles c q e) : RowCompiles c q (compiledRow c q) := by
  simp only [compiledRow, dif_pos h]
  exact h.choose_spec

theorem compiledProgram_exact (c : FiniteChartCode) (hc : c.Compilable)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) (hx : c.Realized x P m)
    (b : Fin c.blocks) (i : Fin (c.dim b)) :
    slotRowValue c.key x P m c.rows[b][i] =
      some ((compiledProgram c).eval
        (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e b i) :=
  compiledRow_correct c c.rows[b][i] (hc.2 b i) x P m hx

/-- The remote discrepancy columns vanish modulo the exact lattice of each block (p. 118: "Make all
other such chunks retained for that patch"). -/
def FiniteChartCode.Absorbs (c : FiniteChartCode) : Prop :=
  ∀ b a, a ∉ c.localChunks b →
    (compiledProgram c).compile.column a b ∈ (compiledProgram c).compile.lattice b

end CriticalFK.I01
