import CriticalFK.P522Core
import LQGMetric.Meas.Geod

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P522

/-- A Borel relation with almost surely at most one value has a single
measurable selector, without requiring its domain to be Borel beforehand. -/
theorem select_partial_ae {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (μ : Measure Ω)
    (G : Set (Ω × Y)) (hG : MeasurableSet G)
    (hu : ∀ᵐ ω ∂μ, ∀ y z, (ω,y) ∈ G → (ω,z) ∈ G → y = z) :
    ∃ f : Ω → Y, Measurable f ∧ ∀ᵐ ω ∂μ, ∀ y, (ω,y) ∈ G → f ω = y := by
  let N := toMeasurable μ {ω | ¬ ∀ y z, (ω,y) ∈ G → (ω,z) ∈ G → y = z}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hu
  have hgood : ∀ ω ∉ N, ∀ y z, (ω,y) ∈ G → (ω,z) ∈ G → y = z := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  let H : Set (Ω × Y) := (Prod.fst ⁻¹' Nᶜ) ∩ G
  have hH : MeasurableSet H :=
    ((measurableSet_toMeasurable _ _).compl.preimage measurable_fst).inter hG
  obtain ⟨f, hf, hgraph⟩ := LQGMetric.exists_measurable_of_partialGraph' hH
    (fun a y z hy hz => hgood a hy.1 y z hy.2 hz.2)
  refine ⟨f, hf, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
  exact fun y hy => hgraph (ω,y) ⟨hω,hy⟩

end CriticalFK.P522
