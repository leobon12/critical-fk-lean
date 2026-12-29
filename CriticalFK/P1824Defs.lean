import CriticalFK.P1159
import CriticalFK.P1822Defs

/-! P1824: `P1621.Gap6`, places of the flags which a block does not cover. A positive node of the tree which lies in a sweep or
a terminal outside of the block is found from tree and marks (`OutAt`, P1824Read); the uncovered flags leave in the limit
exactly what the late nodes of this kind leave (P1824Limit). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1824
open I01 S08 P1153 P1159

/-- The disk at address l carries no request, and a sweep or a terminal outside of the block b owns it. -/
def OutAt (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (l : S12.Address) (w : PalmSample × MosaicMarks) : Prop :=
  ∃ d, finiteCaller w.1 l = some d ∧
    (∀ q ∈ mosaicRequests c.key.requests, ∀ e, mosaicCaller w.1 q.address = some e → ¬ range e.disk.dart ⊆ range d.disk.dart) ∧
    ∃ i, i ∉ c.groups.getD b.val [] ∧ (Owned c P l i w ∨ Kept w.1 P (mosaicRequests c.key.requests) w.2 d.disk i)

/-- The disk at address l lies outside of the block b from some size on. -/
def LateOut {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (l : S12.Address)
    (s : Ω × MosaicMarks) : Prop :=
  ∀ᶠ j in atTop, OutAt c b (x.primary.scale j) l (x.primary.finite j s.1, s.2)

/-- A sweep or a terminal. -/
def Solid : MosaicRequest → Prop
  | .sweep _ _ _ | .terminal _ _ => True
  | _ => False

/-- Every flag has a corner in the cell of a sweep or of a terminal. -/
def Covers (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ t : ST1.Flag (ST4.size x.1), ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r ∧ Solid r ∧
    ∃ k : Fin 3, ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t (ST1.triangleCorner k) ∈
      (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).cell

/-- The chart is realized from some size on. -/
def Real {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (s : Ω × MosaicMarks) : Prop :=
  ∀ᶠ j in atTop, c.Realized (x.primary.finite j s.1) (x.primary.scale j) s.2

/-- Covering holds from some size on, at almost every sample of a chart. -/
def LateCovers : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
  ∀ c : FiniteChartCode, ∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw, Real x c s →
    ∀ᶠ j in atTop, Covers c (x.primary.finite j s.1) (x.primary.scale j) s.2

/-- What holds for almost all pairs of a sample and marks holds on the charts. -/
theorem on_charts {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
    {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L) (c : FiniteChartCode) {Q : Ω × MosaicMarks → Prop}
    (h : ∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw, Real x c s → Q s) : ∀ᵐ s ∂allChartMeasure x.primary c, Q s := by
  have hm : NullMeasurableSet (⋃ bound, stableChartEvent x.primary c bound) (x.primary.law.prod mosaicMarkLaw) :=
    NullMeasurableSet.iUnion fun bound => ((P594.facts_of hx).blocks.2.2 c bound).1
  refine (ae_restrict_iff'₀ hm).2 (h.mono fun s hs hst => hs ?_)
  obtain ⟨bound, hst⟩ := mem_iUnion.1 hst
  exact Eventually.mono hst fun j hj => hj.2

end CriticalFK.P1824
