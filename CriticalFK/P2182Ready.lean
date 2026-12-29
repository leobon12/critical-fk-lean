import CriticalFK.P2182Entry

/-! P2182: for almost every sample and almost all marks, every chart of the sample is read as in P1997: its pieces have spots, and each limit of its cuts is the end of a run. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2182
open I01 P1996 P1997

/-- What is known of one sample with marks: at every separable code whose chart it has. -/
def Known {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) : Prop :=
  ∀ e : LocalChartType, e.1.Separable → (∃ bound, (ω,u) ∈ stableChartEvent y.primary e.1 bound) → (∃ l, Placed y e.1 e.2 (ω,u) l) ∧
    ∀ C : ChartCut e.1, Tendsto (fun j => finiteChartCut e.1 (y.primary.finite j ω) (y.primary.scale j) u) atTop (𝓝 C) → ∃ N, Ready y e.1 (ω,u) C N

theorem known_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface κ y) :
    ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, Known y ω u := by
  have hp := P599.marked_of_surface κ y hy
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  have key : ∀ e : LocalChartType, ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, e.1.Separable → (∃ bound, z ∈ stableChartEvent y.primary e.1 bound) → (∃ l, Placed y e.1 e.2 z l) ∧
      ∀ C : ChartCut e.1, Tendsto (fun j => finiteChartCut e.1 (y.primary.finite j z.1) (y.primary.scale j) z.2) atTop (𝓝 C) → ∃ N, Ready y e.1 z C N := by
    intro e
    by_cases hc : e.1.Separable
    swap
    · exact .of_forall fun z h => absurd h hc
    have hS : ∀ bound, MeasurableSet (stableChartEvent y.primary e.1 bound) := fun bound => measurableSet_setOfPred.2
      (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable y.primary e.1 bound j (X.finite j)))
    have a1 := fun bound => (ae_restrict_iff' (hS bound)).1 (P1469.whole_ae h1 h3 hp hc hg hB bound)
    have a2 := fun bound => (ae_restrict_iff' (hS bound)).1 ((ae_allCharts y.primary e.1 _).1 (placed_ae h1 h3 hy e.1) bound)
    filter_upwards [ae_all_iff.2 a1, ae_all_iff.2 a2, Measure.quasiMeasurePreserving_fst.ae (sane_ae h1 h3 hy)] with z b1 b2 b3 _ ⟨bound, hz⟩
    refine ⟨b2 bound hz e.2, fun C hC => ?_⟩
    obtain ⟨w, hw⟩ := b1 bound hz hz
    obtain ⟨N, r1, r2⟩ := P1772.late_run (hw.strong hg X.scale) hC
    exact ⟨N, b3, r1, r2⟩
  filter_upwards [ae_all_iff.2 fun e => Measure.ae_ae_of_ae_prod (key e)] with ω h
  exact ae_all_iff.2 h

end CriticalFK.P2182
