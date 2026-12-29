import CriticalFK.F01DoubledTopology

/-! The image of a doubled cell is the complement of its internal crosscut. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01

theorem circleMirror_image_subset_circle {J : Set ℂ} (hJ : J ⊆ sphere (0 : ℂ) 1) :
    circleMirror '' (pt '' J) = pt '' J := by
  rw [image_image]
  exact image_congr (fun z hz => circleMirror_fixed (mem_sphere_zero_iff_norm.mp (hJ hz)))

theorem doubledMap_image_compl {W J : Set ℂ} {g : ℂ → ℂ}
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1) (hJ : J ⊆ sphere (0 : ℂ) 1)
    (him : g '' (closedBall (0 : ℂ) 1 ∩ W) = closedBall (0 : ℂ) 1 \ J) :
    doubledMap g '' doubleSource W = (pt '' J)ᶜ := by
  rw [doubledMap_image hb, him, image_sdiff (show Function.Injective pt from OnePoint.coe_injective)]
  change (sphereClosedDisk \ pt '' J) ∪ circleMirror '' (sphereClosedDisk \ pt '' J) = _
  rw [image_sdiff circleMirror.injective, circleMirror_closedDisk, circleMirror_image_subset_circle hJ]
  ext x
  constructor
  · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  · intro hx
    by_cases hk : x ∈ sphereClosedDisk
    · exact Or.inl ⟨hk, hx⟩
    · exact Or.inr ⟨fun hd => hk (sphereDisk_subset_closedDisk hd), hx⟩

theorem connected_complement_plane {F U : Set Sph}
    (hF : IsClosed F) (hFc : IsConnected F) (hU : IsConnected U)
    (he : U = Fᶜ) (hp : pole ∉ U) :
    IsConnected (pt ⁻¹' U) ∧ IsSimplyConnected (pt ⁻¹' U) := by
  obtain ⟨x, hx⟩ := hU.nonempty
  have hcomp : IGBlueprint.IsComp Fᶜ U := by
    refine ⟨x, he ▸ hx, ?_⟩
    rw [← he]
    exact (hU.isPreconnected.subset_connectedComponentIn hx Subset.rfl).antisymm
      (connectedComponentIn_subset _ _)
  exact (IGBlueprint.Lib.SphereRiemann.isSimplyConnected_preimage_pt' hF hFc hcomp hp).2

end CriticalFK.F01
