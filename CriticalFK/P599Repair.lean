import CriticalFK.I01StatementsActualFamilies
import CriticalFK.I01StatementsActualSpatial

/-! Two named inputs which are too weak for the family statements, in the repaired form. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P599
open I01

/-- `I01.ChartsFromInput` with the Borel functions chosen BEFORE the surface: success, cut, places of
the pieces and protection are read from the embedded input and the marks by the same functions for all
surfaces of one kind, for all perimeters, units and readings. -/
def SharedCharts : Prop :=
  ∀ (κ : SurfaceKind) (c : FiniteChartCode), c.Separable →
    (∃ S : Set (SurfaceInput × MosaicMarks), MeasurableSet S ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
        (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
        ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw,
          (∃ bound, z ∈ stableChartEvent x.primary c bound) ↔ markedInput x z ∈ S) ∧
    (∃ C : SurfaceInput × MosaicMarks → ChartCut c, Measurable C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
        (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
        ∀ᵐ z ∂allChartMeasure x.primary c, L.cut c z = C (markedInput x z)) ∧
    ∀ g, g ≠ ReadChart.finite → ∀ b : Fin c.blocks,
      (∃ W : SurfaceInput × MosaicMarks → ℕ → ℕ → Bool, Measurable W ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
          (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
          ∀ᵐ z ∂allChartMeasure x.primary c, blockPlaces g x c b z = W (markedInput x z)) ∧
      ∀ K : Set ℂ, IsCompact K → ∃ S : Set (SurfaceInput × MosaicMarks), MeasurableSet S ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
          (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
          ∀ᵐ z ∂allChartMeasure x.primary c, BlockProtects g x c b K z ↔ markedInput x z ∈ S

/-- `I01.RawSurfaceExtractionExists` as the family statements need it. -/
def SharedExtraction : Prop :=
  ∃ Λ : Measure SurfaceInput, IsSharedInput Λ ∧ ∀ (P : ℕ → ℝ) (T : CostUnits) (N : ℕ),
    (∀ j, 0 < P j) → Tendsto P atTop atTop → T.Positive →
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (x : RawSurfaceData Ω) (r : ℕ → ℕ),
      StandardBorelSpace Ω ∧ StrictMono r ∧ (∀ j < N, r j = j) ∧ x.primary.scale = P ∘ r ∧
      (∀ a, primaryPast x.primary a ≤ m) ∧ Measurable (fun ω => (x.primary.limit ω).sources) ∧
      (∀ s, StrictMono s → IsRawChartExtraction (x.restrict s)) ∧
      HasSurfaceLimits x (T.restrict r) ∧ x.primary.law.map (surfaceInput x) = Λ

/-- The repaired statement implies the old one. -/
theorem chartsFromInput_of_shared (h : SharedCharts) : ChartsFromInput := by
  intro κ Ω _ x T F L hb c hc
  obtain ⟨⟨S,hS,h1⟩,⟨C,hC,h2⟩,h3⟩ := h κ c hc
  refine ⟨⟨S,hS,h1 Ω x T F L hb⟩,⟨C,hC,h2 Ω x T F L hb⟩,fun g hg b => ?_⟩
  obtain ⟨⟨W,hW,h4⟩,h5⟩ := h3 g hg b
  refine ⟨⟨W,hW,h4 Ω x T F L hb⟩,fun K hK => ?_⟩
  obtain ⟨S,hS,h6⟩ := h5 K hK
  exact ⟨S,hS,h6 Ω x T F L hb⟩

end CriticalFK.P599
