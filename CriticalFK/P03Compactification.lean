import CriticalFK.P03Completion
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
open Set Filter Topology UniformSpace
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem compactification {Y S : Type*} [MetricSpace Y] [MetricSpace S]
    [CompactSpace S] (j : Y → S) (hj : Topology.IsEmbedding j)
    (hd : DenseRange j) (hsmall : ShrinkingDiameters j)
    (hsep : SeparatedEnds j) (hY : IsLengthSpace Y) :
    (∃ e : Completion Y ≃ₜ S, ∀ y : Y, e (y : Completion Y) = j y) ∧
      CompactSpace (Completion Y) ∧ IsLengthSpace (Completion Y) := by
  let di : IsDenseInducing j := ⟨hj.isInducing, hd⟩
  have hcauchy (p : S) : Cauchy (comap j (𝓝 p)) := by
    refine Metric.cauchy_iff.2 ⟨di.comap_nhds_neBot p, ?_⟩
    intro ε hε
    obtain ⟨U, hU, hdiam⟩ := hsmall p ε hε
    exact ⟨j ⁻¹' U, preimage_mem_comap hU, fun x hx y hy => hdiam x y hx hy⟩
  let f : S → Completion Y := di.extend ((↑) : Y → Completion Y)
  have hlim (p : S) : Tendsto ((↑) : Y → Completion Y)
      (comap j (𝓝 p)) (𝓝 (f p)) := by
    obtain ⟨z, hz⟩ := CompleteSpace.complete
      ((hcauchy p).map (Completion.uniformContinuous_coe Y))
    have he : f p = z := di.extend_eq_of_tendsto hz
    rwa [he]
  have hf : Continuous f := di.continuous_extend fun p => ⟨f p, hlim p⟩
  have he (y : Y) : f (j y) = (y : Completion Y) :=
    di.extend_eq (Completion.continuous_coe Y) y
  have hi : Function.Injective f := by
    intro p q hpq
    by_contra hne
    obtain ⟨U, hU, V, hV, c, hc, hdist⟩ := hsep p q hne
    have := di.comap_nhds_neBot p
    have := di.comap_nhds_neBot q
    have hbound (x : Y) (hx : j x ∈ U) : c ≤ dist (x : Completion Y) (f q) := by
      apply ge_of_tendsto (tendsto_const_nhds.dist (hlim q))
      filter_upwards [preimage_mem_comap hV] with y hy
      simpa using hdist x y hx hy
    have hbound' : c ≤ dist (f p) (f q) := by
      apply ge_of_tendsto ((hlim p).dist tendsto_const_nhds)
      filter_upwards [preimage_mem_comap hU] with x hx
      exact hbound x hx
    rw [hpq, dist_self] at hbound'
    exact (not_le_of_gt hc) hbound'
  have hs : Function.Surjective f := by
    rw [← range_eq_univ]
    apply (isCompact_range hf).isClosed.closure_eq.symm.trans
    apply Dense.closure_eq
    apply Completion.denseRange_coe.mono
    rintro _ ⟨y, rfl⟩
    exact ⟨j y, he y⟩
  let e : S ≃ₜ Completion Y :=
    (Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  have hcompact : CompactSpace (Completion Y) :=
    ⟨by simpa [Set.range_eq_univ.2 hs] using isCompact_range hf⟩
  refine ⟨⟨e.symm, ?_⟩, hcompact, completion_length hY⟩
  intro y
  apply e.injective
  rw [e.apply_symm_apply]
  exact (he y).symm

end CriticalFK.P03
