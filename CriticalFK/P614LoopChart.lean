import CriticalFK.P170Loops
import CriticalFK.S43Defs
import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.N11_3FinStp

/-! A simple spherical loop has an omitted point in a fixed countable
dense family. Sending that point to infinity puts its entire trace in a
bounded planar chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint

namespace CriticalFK.P614
open ST3 (Loop LoopCircle ParametrizedLoop)

theorem interior_loop_trace {L : Loop} (hL : L.IsSimple) :
    interior L.trace = ∅ := by
  obtain ⟨η, rfl, hi⟩ := hL
  let f : ℝ → Sph := fun t => η ((t / 2 : ℝ) : LoopCircle)
  let g : ℝ → Sph := fun t => η (((t + 1) / 2 : ℝ) : LoopCircle)
  have hf : Continuous f := η.continuous.comp (continuous_quot_mk.comp (by fun_prop))
  have hg : Continuous g := η.continuous.comp (continuous_quot_mk.comp (by fun_prop))
  have hfi : InjOn f (Icc 0 1) := by
    intro s hs t ht h
    have he : s / 2 = t / 2 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
        (by constructor <;> linarith [hs.1, hs.2])
        (by constructor <;> linarith [ht.1, ht.2])).1 (hi h)
    linarith
  have hgi : InjOn g (Icc 0 1) := by
    intro s hs t ht h
    have he : (s + 1) / 2 = (t + 1) / 2 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := 0)
        (by constructor <;> linarith [hs.1, hs.2])
        (by constructor <;> linarith [ht.1, ht.2])).1 (hi h)
    linarith
  have hf0 : interior (f '' Icc 0 1) = ∅ := by
    rw [← Lib.N5_2.trace_ofFun hf.continuousOn]
    exact Lib.N74_1Full.interior_trace (Lib.N11_3Fin.simple_ofFun hf.continuousOn hfi)
  have hg0 : interior (g '' Icc 0 1) = ∅ := by
    rw [← Lib.N5_2.trace_ofFun hg.continuousOn]
    exact Lib.N74_1Full.interior_trace (Lib.N11_3Fin.simple_ofFun hg.continuousOn hgi)
  have he : (ST3.loopOf η).trace = f '' Icc 0 1 ∪ g '' Icc 0 1 := by
    rw [ST3.trace_loopOf]
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico t
      by_cases h : u ≤ 1 / 2
      · left
        refine ⟨2 * u, ⟨by linarith [hu.1], by linarith⟩, ?_⟩
        simp [f]
      · right
        refine ⟨2 * u - 1, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        simp [g]
    · rintro _ (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  rw [he, interior_union_isClosed_of_interior_empty
    (isCompact_Icc.image hf).isClosed hg0, hf0]

theorem loop_omits_dense_point {L : Loop} (hL : L.IsSimple) :
    ∃ n : ℕ, pt (TopologicalSpace.denseSeq ℂ n) ∉ L.trace := by
  have hn : (pt ⁻¹' L.trace)ᶜ.Nonempty := by
    by_contra h
    have hs : range pt ⊆ L.trace := by
      intro x hx
      obtain ⟨z, rfl⟩ := hx
      by_contra hz
      exact h ⟨z, hz⟩
    have he : L.trace = univ := by
      apply eq_univ_of_univ_subset
      rw [← OnePoint.denseRange_coe.closure_range]
      exact (P170.trace_isClosed L).closure_subset_iff.2 hs
    have := interior_loop_trace hL
    rw [he, interior_univ] at this
    exact Set.univ_nonempty.ne_empty this
  exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open
    ((P170.trace_isClosed L).preimage OnePoint.continuous_coe).isOpen_compl hn

theorem compact_sphere_subset_disk {c : Set Sph} (hc : IsCompact c)
    (hp : pole ∉ c) : ∃ r : ℝ, c ⊆ S43.disk r := by
  have hs : c ⊆ range pt := by
    intro x hx
    cases x using OnePoint.rec with
    | infty => exact (hp hx).elim
    | coe z => exact ⟨z, rfl⟩
  have hk : IsCompact (pt ⁻¹' c) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hs).2 hc
  obtain ⟨r, hr⟩ := hk.isBounded.subset_ball (0 : ℂ)
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := hs hx
  exact ⟨z, hr hx, rfl⟩

theorem loop_bounded_in_chart {L : Loop} {z : ℂ} (hz : pt z ∉ L.trace) :
    ∃ r : ℝ, Lib.SphereTopology.toPole z '' L.trace ⊆ S43.disk r := by
  apply compact_sphere_subset_disk
    ((P170.trace_isCompact L).image (Lib.SphereTopology.toPole z).continuous)
  rintro ⟨x, hx, he⟩
  exact hz ((Lib.SphereTopology.toPole z).injective
    (he.trans (Lib.SphereTopology.toPole_self z).symm) ▸ hx)

end CriticalFK.P614
