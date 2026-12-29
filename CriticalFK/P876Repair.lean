import CriticalFK.P876Shared

/-! Proposed repair of `I01.MosaicPiece.inputs`: the slots which a bridge consumes are
counted from the threshold itself, not from the active slot (paper p.116). Only the bridge
case changes. The definitions below repeat the chain of `I01` for the new interface, so that
the corrected `P553.Gap2` is a compiled proposition. It is NOT proved here. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P876
open I01

/-- New text of the bridge case; every other case is the old one. -/
def pieceInputs {x : PalmSample} (p : MosaicPiece x) : List (List (ℕ × ℕ)) :=
  match p.request with
  | .bridge _ _ => p.inputs.map fun l => l.map fun a => (a.1, 0)
  | _ => p.inputs

/-- The labels of every interface are unchanged, so all physical arcs, all named ports and
all common occurrences are unchanged too. -/
theorem pieceInputs_labels {x : PalmSample} (p : MosaicPiece x) :
    (pieceInputs p).map (List.map Prod.fst) = p.inputs.map (List.map Prod.fst) := by
  unfold pieceInputs
  split
  · simp [Function.comp_def]
  · rfl

def interface (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (q : BoundaryPort) : List (ℕ × ℕ) :=
  match (finiteMosaicPieces x P h m)[q.1]? with
  | none => []
  | some z => ((if q.2.1 then z.outputs else pieceInputs z)[q.2.2]?).getD []

def rowsOf (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (group : List ℕ) : List SlotRowQuery :=
  (group.flatMap (piecePorts · true)).flatMap fun s =>
    (group.flatMap (piecePorts · false)).flatMap fun t =>
      let rev := transportReversed (interface x P h m s) (interface x P h m t)
      (List.range (transportValues (interface x P h m s)
        (interface x P h m t) rev).length).flatMap fun r =>
          [.transport s t rev r, .threshold s t rev r]

def codeOf (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (groups : List (List ℕ)) : FiniteChartCode where
  key := chartKey x h
  groups := groups
  ports := portSignature ((chartPorts h true ++ chartPorts h false).map
    fun q => (interface x P h m q).map Prod.fst)
  transports := (chartPorts h true).flatMap fun s => (chartPorts h false).map fun t =>
    let rev := transportReversed (interface x P h m s) (interface x P h m t)
    transportSignature (interface x P h m s) (interface x P h m t) rev
  rows := groups.map fun g => (g.flatMap (pieceRows h) ++ rowsOf x P h m g).dedup

def Realized (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  finiteMosaicAdmissible x P c.key.requests m ∧ codeOf x P c.key.requests m c.groups = c

def rowValue (k : SlotChartKey) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    SlotRowQuery → Option ℤ
  | .transport s c rev r | .threshold s c rev r =>
      (transportValues (interface x P k.requests m s) (interface x P k.requests m c) rev)[r]?
  | q => slotRowValue k x P m q

def RowCompiles (c : FiniteChartCode) (q : SlotRowQuery)
    (e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks) : Prop :=
  ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), Realized c x P m →
    rowValue c.key x P m q =
      some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e)

def row (c : FiniteChartCode) (q : SlotRowQuery) :
    S12.SlotExpression c.key.schema.first.length c.key.schema.chunks :=
  if h : ∃ e, RowCompiles c q e then h.choose else .unit 0

def Compilable (c : FiniteChartCode) : Prop :=
  (∀ e e' : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks,
    (∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), Realized c x P m →
      e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e =
        e'.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) →
    e.compile = e'.compile) ∧
  ∀ b : Fin c.blocks, ∀ i : Fin (c.dim b), ∃ e, RowCompiles c c.rows[b][i] e

def program (c : FiniteChartCode) :
    S12.ProjectionProgram c.key.schema.first.length c.key.schema.chunks c.blocks c.dim :=
  { compiledProgram c with row := fun b i => row c c.rows[b][i] }

def law {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere) (h : ℕ) : Measure (Ω × MosaicMarks) :=
  let c := (chartIndex h).1
  if Compilable c then
    ((p.law.prod mosaicMarkLaw).restrict {z | ∀ᶠ j in atTop,
      boundedChartMarks c (chartIndex h).2 z.2 ∧
        Realized c (p.finite j z.1) (p.scale j) z.2}).restrict
      {z | RetainedChart p buffers c z} else 0

def patchVectors (c : FiniteChartCode) (β : ℕ → ℕ) : Set (IntVec c.key.schema.first.length) :=
  {y | SinglePatch ((program c).compile.M y) ∧
    ∀ b, (program c).compile.M y b ∈ intBox (c.dim b) (β ((program c).complexity b))}

/-- `P553.CoordinateGeneration` for the corrected interface; family 1 is `P553.Gap2`. -/
def Generation_repaired (family : Fin 4) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    IsMarkedPrimaryExtraction p → ∃ β : ℕ → ℕ,
      ∀ k, ∀ᵐ _z ∂law p buffers k,
        ∀ i : Fin (chartIndex k).1.key.schema.first.length,
          P553.coordinateFamily ((chartIndex k).1.key.schema.first[i]) = family →
          Pi.single i (1 : ℤ) ∈ Submodule.span ℤ (patchVectors (chartIndex k).1 β)

def Gap2_repaired : Prop := Generation_repaired 1

#print axioms pieceInputs_labels

end CriticalFK.P876
