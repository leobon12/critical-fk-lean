import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! P335: closed and Borel relations with a quantifier over a compact or sigma-compact set. -/
noncomputable section
open Set MeasureTheory Topology
namespace CriticalFK.P335

variable {P K Z : Type*} [TopologicalSpace P] [TopologicalSpace K]
    [TopologicalSpace Z] [T2Space Z]

theorem isClosed_exists_compact {S : Set K} (hS : IsCompact S) {f g : P × K → Z}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {p : P | ∃ k ∈ S, f (p, k) = g (p, k)} := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hi : Continuous fun q : P × S => ((q.1, (q.2 : K)) : P × K) := by fun_prop
  have h := isClosedMap_fst_of_compactSpace (X := P) (Y := S) _
    (isClosed_eq (hf.comp hi) (hg.comp hi))
  convert h using 1
  ext p
  constructor
  · rintro ⟨k, hk, e⟩; exact ⟨(p, ⟨k, hk⟩), e, rfl⟩
  · rintro ⟨⟨p', k⟩, e, rfl⟩; exact ⟨k, k.2, e⟩

theorem measurableSet_exists_sigma [MeasurableSpace P] [OpensMeasurableSpace P]
    {S : Set K} (hS : IsSigmaCompact S) {f g : P × K → Z}
    (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {p : P | ∃ k ∈ S, f (p, k) = g (p, k)} := by
  obtain ⟨C, hC, rfl⟩ := hS
  have he : {p : P | ∃ k ∈ ⋃ n, C n, f (p, k) = g (p, k)} =
      ⋃ n, {p : P | ∃ k ∈ C n, f (p, k) = g (p, k)} := by
    ext p
    constructor
    · rintro ⟨k, hk, e⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hk
      exact mem_iUnion.2 ⟨n, k, hn, e⟩
    · intro h
      obtain ⟨n, k, hn, e⟩ := mem_iUnion.1 h
      exact ⟨k, mem_iUnion.2 ⟨n, hn⟩, e⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (isClosed_exists_compact (hC n) hf hg).measurableSet

theorem isSigmaCompact_open_inter_closed {M : Type*} [PseudoEMetricSpace M] [CompactSpace M]
    {U C : Set M} (hU : IsOpen U) (hC : IsClosed C) : IsSigmaCompact (U ∩ C) := by
  obtain ⟨F, hF, -, hUn, -⟩ := hU.exists_iUnion_isClosed
  refine ⟨fun n => F n ∩ C, fun n => ((hF n).inter hC).isCompact, ?_⟩
  rw [← iUnion_inter, hUn]

end CriticalFK.P335
