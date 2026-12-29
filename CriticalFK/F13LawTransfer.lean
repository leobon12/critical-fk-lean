import CriticalFK.ST3Joint
import Mathlib.Topology.Sequences

open Set Filter Topology TopologicalSpace MeasureTheory

namespace CriticalFK.F13

/-- A deterministic sequential criterion transfers weak convergence, even when
validity is specified only on each sample space. No measurability of either
relation is required. Sample spaces may vary with the index. -/
theorem relation_law_transfer {E F : Type*}
    [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (X : ℕ → ST3.RandomElement (E × F)) (Y : ST3.RandomElement (E × F))
    (R L : Set (E × F))
    (hseq : ∀ (u : ℕ → E) (v : ℕ → F) (x : E) (y : F),
      (∀ n, (u n, v n) ∈ R) → (x, y) ∈ L →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y))
    (hR : ∀ n, ∀ᵐ ω ∂((X n).probability : @Measure (X n).Sample (X n).sampleMeasurable),
      (X n).value ω ∈ R)
    (hL : ∀ᵐ ω ∂(Y.probability : @Measure Y.Sample Y.sampleMeasurable), Y.value ω ∈ L)
    (h : ST3.ConvergesInLaw (fun n => (X n).map Prod.fst measurable_fst)
      (Y.map Prod.fst measurable_fst)) : ST3.ConvergesInLaw X Y := by
  have hm (Z : ST3.RandomElement (E × F)) :
      (Z.map Prod.fst measurable_fst).law = Z.law.map Prod.fst := by
    letI := Z.sampleMeasurable
    apply Subtype.ext
    exact (Measure.map_map measurable_fst Z.measurable_value).symm
  have hinput : Tendsto (fun n => (X n).law.map Prod.fst) atTop (𝓝 (Y.law.map Prod.fst)) := by
    simpa only [ST3.ConvergesInLaw, hm] using h
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  let A : Set E := closure (Prod.fst '' (R ∩ C))
  have hA : IsClosed A := isClosed_closure
  have hlimit (x : E) (y : F) (hxy : (x, y) ∈ L) (hx : x ∈ A) : (x, y) ∈ C := by
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hx
    choose z hz hzu using hu
    have hfst : ∀ n, (z n).1 = u n := hzu
    have hv := hseq u (fun n => (z n).2) x y (fun n => by
      rw [← hfst n]; exact (hz n).1) hxy ht
    apply hC.mem_of_tendsto (ht.prodMk_nhds hv)
    exact Filter.Eventually.of_forall fun n => by rw [← hfst n]; exact (hz n).2
  have hupper (n : ℕ) : ((X n).law : Measure (E × F)) C ≤
      ((X n).law.map Prod.fst : Measure E) A := by
    letI := (X n).sampleMeasurable
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_fst hA.measurableSet]
    change (((X n).probability : Measure (X n).Sample).map (X n).value) C ≤
      (((X n).probability : Measure (X n).Sample).map (X n).value) (Prod.fst ⁻¹' A)
    rw [Measure.map_apply (X n).measurable_value hC.measurableSet,
      Measure.map_apply (X n).measurable_value (measurable_fst hA.measurableSet)]
    apply measure_mono_ae
    filter_upwards [hR n] with ω hω
    intro hωC
    exact subset_closure ⟨(X n).value ω, ⟨hω, hωC⟩, rfl⟩
  have hlower : (Y.law.map Prod.fst : Measure E) A ≤ (Y.law : Measure (E × F)) C := by
    letI := Y.sampleMeasurable
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst hA.measurableSet]
    change ((Y.probability : Measure Y.Sample).map Y.value) (Prod.fst ⁻¹' A) ≤
      ((Y.probability : Measure Y.Sample).map Y.value) C
    rw [Measure.map_apply Y.measurable_value (measurable_fst hA.measurableSet),
      Measure.map_apply Y.measurable_value hC.measurableSet]
    apply measure_mono_ae
    filter_upwards [hL] with ω hω
    exact fun hωA => hlimit _ _ hω hωA
  exact (limsup_le_limsup (Filter.Eventually.of_forall hupper)).trans
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hinput hA).trans hlower)

end CriticalFK.F13
