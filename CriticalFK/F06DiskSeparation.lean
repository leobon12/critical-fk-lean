import CriticalFK.F06PlanarDisk
import CriticalFK.F06SphereTopology
import IGBlueprint.Lib.SphereTopology

/-! # Separating two sphere continua by an embedded disk -/

namespace CriticalFK.F06

open Set Metric Topology
open IGBlueprint IGBlueprint.Lib.SphereTopology

/-- Disjoint nonempty continua on a topological sphere can be separated by a closed
embedded disk. The first continuum lies in the open disk, the second misses its closure.
The embedding is a chart of the entire punctured sphere. -/
theorem sphere_disk_separation {X : Type*} [TopologicalSpace X] (hX : IsTopSphere X)
    {A B : Set X} (hA : IsCompact A) (hcA : IsConnected A)
    (hB : IsCompact B) (hcB : IsConnected B) (hd : Disjoint A B) :
    ∃ ψ : ℂ → X, IsOpenEmbedding ψ ∧ ∃ r : ℝ, 0 < r ∧
      A ⊆ ψ '' ball 0 r ∧ ψ '' closedBall 0 r ⊆ Bᶜ := by
  obtain ⟨s⟩ := hX
  have : T2Space X := s.isEmbedding.t2Space
  obtain ⟨b, hb⟩ := hcB.nonempty
  obtain ⟨φ, hφ, hrange⟩ := MoT.Pf.S01_M2.exists_chart (s b)
  let e₀ : OnePoint ℂ ≃ₜ Sphere :=
    OnePoint.equivOfIsEmbeddingOfRangeEq (s b) φ hφ.isEmbedding hrange
  let e : Sph ≃ₜ X := e₀.trans s.symm
  have he : e pole = b := by
    change s.symm (s b) = b
    exact s.symm_apply_apply b
  let C := e ⁻¹' B
  let D := e ⁻¹' A
  have hC : IsClosed C := hB.isClosed.preimage e.continuous
  have hcC : IsConnected C := e.isConnected_preimage.2 hcB
  have hcD : IsConnected D := e.isConnected_preimage.2 hcA
  have hpC : pole ∈ C := by change e pole ∈ B; rwa [he]
  have hDC : D ⊆ Cᶜ := fun z hz hzC => disjoint_left.1 hd hz hzC
  obtain ⟨a, ha⟩ := hcD.nonempty
  let V := connectedComponentIn Cᶜ a
  have hDV : D ⊆ V := hcD.isPreconnected.subset_connectedComponentIn ha hDC
  have hV : IsComp Cᶜ V := ⟨a, hDC ha, rfl⟩
  obtain ⟨hU, hcU, hscU⟩ := isSimplyConnected_preimage_pt hC hcC hpC hV
  have hpD : pole ∉ D := fun h => hDC h hpC
  have hDc : IsCompact D := e.isCompact_preimage.2 hA
  have hKD : IsCompact (pt ⁻¹' D) :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isCompact_preimage' hDc (by
      intro z hz
      induction z using OnePoint.rec with
      | infty => exact (hpD hz).elim
      | coe w => exact ⟨w, rfl⟩)
  have hKn : (pt ⁻¹' D).Nonempty := (isConnected_preimage_pt hcD hpD).nonempty
  obtain ⟨H, r, hr, hDH, hHV⟩ := planar_disk_enclosure hKD hKn hU hcU hscU
    (preimage_mono hDV)
  refine ⟨e ∘ pt ∘ H, e.isOpenEmbedding.comp
    ((OnePoint.isOpenEmbedding_coe (X := ℂ)).comp H.isOpenEmbedding), r, hr, ?_, ?_⟩
  · intro x hx
    have hxD : e.symm x ∈ D := by change e (e.symm x) ∈ A; simpa using hx
    have hi := image_preimage_pt hpD
    obtain ⟨z, hz, hzx⟩ := hi.symm ▸ hxD
    obtain ⟨w, hw, hwz⟩ := hDH hz
    refine ⟨w, hw, ?_⟩
    change e (pt (H w)) = x
    rw [hwz, hzx, e.apply_symm_apply]
  · rintro _ ⟨w, hw, rfl⟩ hb'
    exact connectedComponentIn_subset Cᶜ a (hHV ⟨w, hw, rfl⟩) hb'

end CriticalFK.F06
