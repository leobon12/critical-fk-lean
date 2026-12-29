import CriticalFK.F01HolomorphicCharts
import Mathlib.Topology.Connected.Clopen

/-! Topological completion tools for a compact spherical source. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pole)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem punctured_nhds_neBot (S : P.Space ≃ₜ Sph) (p : P.Space) : NeBot (𝓝[≠] p) := by
  have he : S.symm ⁻¹' ({p}ᶜ : Set P.Space) = ({S p}ᶜ : Set Sph) := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, S.symm_apply_eq]
  have hm := S.symm.isOpenEmbedding.map_nhdsWithin_preimage_eq ({p}ᶜ) (S p)
  rw [he, S.symm_apply_apply] at hm
  rw [← hm]
  infer_instance

theorem spherical_injection_isOpenMap (S : P.Space ≃ₜ Sph) {f : P.Space → Sph}
    (hc : Continuous f) (hi : Function.Injective f) : IsOpenMap f := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, _, hxC⟩ := P.exists_holomorphicChart S x
  let U : Set ℂ := c.target ∩ c.symm ⁻¹' V
  have hU : IsOpen U := c.continuousOn_symm.isOpen_inter_preimage c.open_target hV
  have hxU : c x ∈ U := ⟨c.map_source hxC, by change c.symm (c x) ∈ V; rwa [c.left_inv hxC]⟩
  have hfc : ContinuousOn (fun z => f (c.symm z)) U :=
    hc.comp_continuousOn (c.continuousOn_symm.mono inter_subset_left)
  have hfi : InjOn (fun z => f (c.symm z)) U :=
    fun z hz w hw he => c.symm.injOn hz.1 hw.1 (hi he)
  have hO := isOpen_image_sphere hU hfc hfi
  have hmem : f x ∈ (fun z => f (c.symm z)) '' U :=
    ⟨c x, hxU, by simpa only [c.left_inv hxC]⟩
  apply mem_of_superset (hO.mem_nhds hmem)
  rintro y ⟨z, hz, rfl⟩
  exact ⟨c.symm z, hz.2, rfl⟩

theorem spherical_injection_surjective (S : P.Space ≃ₜ Sph) {f : P.Space → Sph}
    (hc : Continuous f) (hi : Function.Injective f) : Function.Surjective f := by
  have hop : IsOpen (range f) := (P.spherical_injection_isOpenMap S hc hi).isOpen_range
  have hcl : IsClosed (range f) := hc.isClosedMap.isClosed_range
  have he : range f = univ := (show IsClopen (range f) from ⟨hcl, hop⟩).eq_univ
    ⟨f (S.symm pole), mem_range_self _⟩
  intro y
  change y ∈ range f
  rw [he]
  exact mem_univ y

end CriticalFK.F01.SidePairing
