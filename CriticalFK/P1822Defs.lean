import CriticalFK.P1621Plan
import CriticalFK.P1587Places
import CriticalFK.P705Sides
import CriticalFK.P783Sides
import CriticalFK.P1672

/-! P1822: the notions for `P1621.Gap4` (places of the callers below the entries of a block, in the chart `marks`).
A positive node of the tree is a side of a loop of the sphere, and the side is found by its area. The limit of the refined
cell is what the late positive nodes below the entry leave: `⋂ n, closure (⋃ e ≥ n, sides of area (area of e))`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1822
open I01 P701
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- The caller at address a of the continuation of entry i of block b. Its cell is `refinedCell … (.inl (i,a))`. -/
def entryAt (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) :=
  (cutEntry c x P m (some b) i).bind fun d => descendCaller x.2.1 d a

/-- The caller at address e of the tree has a strictly smaller disk than the caller `entryAt`. (Strictly: a terminal which
was stopped is a part of the caller at its own address.) -/
def Under (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (e : S12.Address) : Prop :=
  ∃ d d', entryAt c b i a x P m = some d ∧ finiteCaller x e = some d' ∧ range d'.disk.dart ⊂ range d.disk.dart

/-- A positive node which is not one of the two sides of the central loop. -/
def Node (t : S12.PrimaryInput) (e : S12.Address) : Prop :=
  e ≠ [] ∧ e ≠ [0] ∧ ∃ v, t e = .inr v ∧ v.2.1 = true

/-- Area of a node, in the units of the tree. -/
def nodeArea (t : S12.PrimaryInput) (e : S12.Address) : ℝ≥0∞ :=
  match t e with
  | .inl _ => 0
  | .inr v => v.2.2.2.2.2.1

/-- The sides of loops whose area (total area `exp (2 h)`) is A. -/
def sidesOf (s : ST2.State × LoopCollection) (h : ℝ) (A : ℝ≥0∞) : Set ST1.Sphere :=
  {z | ∃ (i : Occurrence s.2) (b : Bool), z ∈ S08.sideDomain (occurrenceLoop i) b ∧
    ENNReal.ofReal (Real.exp (2 * h)) * (s.1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop i) b) = A}

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The caller e lies below the entry from some size on. -/
def Late (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address)
    (s : Ω × MosaicMarks) (e : S12.Address) : Prop :=
  ∀ᶠ j in atTop, Under c b i a (x.primary.finite j s.1) (x.primary.scale j) s.2 e

/-- Limit of the finite cells of the caller e. -/
def limitCell (x : RawSurfaceData Ω) (ω : Ω) (e : S12.Address) : Set ST1.Sphere :=
  spatialUpperLimit fun j => finitePrimaryCell x.primary ω j e

end

/-- Is the caller e below the entry from some size on? -/
def lateReading (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) : P1621.Reading Prop c where
  measure x := allChartMeasure x.primary c
  holds x _ s v := Late x c b i a s e ↔ v
  ac x := P1621.charts_ac x c

/-- **(A)** Which nodes lie below an entry is read from tree and marks. -/
def LateRead : Prop := ∀ c, P1621.Used c → ∀ (b : Fin c.blocks) (i : ℕ) (a e : S12.Address),
  P1621.ReadBy P1621.Alike (lateReading c b i a e)

/-- **(B)** The limit of the refined cell is what the late positive nodes below the entry leave. -/
def CellFromNodes : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
  ∀ c, P1621.Used c → ∀ (b : Fin c.blocks) (i : ℕ) (a : S12.Address), ∀ᵐ s ∂allChartMeasure x.primary c,
    (spatialUpperLimit fun j => x.primary.placement s.1 j ''
      refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (.inl (i,a))) =
    ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧ Late x c b i a s e},
      limitCell x s.1 e)

/-- **(C)** The limit cell of a positive node is the closed side of a loop, and the loops have no other side of this area. -/
def NodeIsSide : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ᵐ ω ∂x.primary.law, ∀ e, Node (x.primary.limit ω).tree e →
    limitCell x ω e = closure (sidesOf (x.sphere ω).1.1 (x.height ω) (nodeArea (x.primary.limit ω).tree e))

end CriticalFK.P1822
