import CriticalFK.P701Gaps

/-! `P701.Gap2` (`UniversalView`) is the conjunction of two independent statements (`universalView_iff`):
`UniversalReaders`, the Borel functions which read a chart, and `CommonTree`, one conditional law of the tree given the
marked sphere for ALL surfaces. The second one does not follow from the clauses of `IsSurface`; the first one is the repaired text of the gap. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1621
open I01 P701

/-- The reading functions of `P701.ViewData`, without a law of the tree. -/
structure ViewReaders where
  stable : FiniteChartCode → Set ChartView
  cut : (c : FiniteChartCode) → ChartView → ChartCut c
  places : (c : FiniteChartCode) → Fin c.blocks → ChartView → ℕ → ℕ → Bool
  protects : (c : FiniteChartCode) → Fin c.blocks → Set ℂ → Set ChartView

def ViewReaders.IsBorel (V : ViewReaders) : Prop :=
  ∀ c, MeasurableSet (V.stable c) ∧ Measurable (V.cut c) ∧
    ∀ b, Measurable (V.places c b) ∧ ∀ K, IsCompact K → MeasurableSet (V.protects c b K)

/-- V reads the charts of the surface x with blocks L. -/
def ViewReaders.Reads (V : ViewReaders) {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (L : BlockLimits Ω) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → c.HasReservoir →
    (∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw,
      s ∈ (⋃ bound, stableChartEvent x.primary c bound) ↔ chartView x s ∈ V.stable c) ∧
    ∀ᵐ s ∂allChartMeasure x.primary c, L.cut c s = V.cut c (chartView x s) ∧
      ∀ b, blockPlaces .marks x c b s = V.places c b (chartView x s) ∧
        ∀ K : Set ℂ, IsCompact K → (BlockProtects .marks x c b K s ↔ chartView x s ∈ V.protects c b K)

/-- The repaired text of `P701.Gap2`: the readers serve every surface. -/
def UniversalReaders : Prop :=
  ∃ V : ViewReaders, V.IsBorel ∧ ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L → V.Reads x L

/-- q is the conditional law of the tree given the marked sphere for x. -/
def HasTreeLaw {Ω : Type} [MeasurableSpace Ω] (q : Kernel MarkedTarget S12.PrimaryInput)
    (x : RawSurfaceData Ω) : Prop :=
  x.primary.law.map (treeView x) =
    (x.primary.law.map fun ω => markedTarget (x.sphere ω) (x.height ω)) ⊗ₘ q

/-- The other half of `P701.Gap2`: one conditional law for all surfaces. NOT a consequence of `IsSurface`. -/
def CommonTree : Prop :=
  ∃ q : Kernel MarkedTarget S12.PrimaryInput, IsMarkovKernel q ∧
    ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → HasTreeLaw q x

theorem universalView_iff : UniversalView ↔ UniversalReaders ∧ CommonTree := by
  constructor
  · rintro ⟨V,h1,h2,h3,h4⟩
    exact ⟨⟨⟨V.stable,V.cut,V.places,V.protects⟩,h2,h4⟩,V.tree,h1,h3⟩
  · rintro ⟨⟨V,h2,h4⟩,q,h1,h3⟩
    exact ⟨⟨q,V.stable,V.cut,V.places,V.protects⟩,h1,h2,h3,h4⟩

end CriticalFK.P1621
