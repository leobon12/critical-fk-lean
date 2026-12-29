import CriticalFK.F01DoubledMap

/-! The two halves of a doubled peripheral cell and their images. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt)

namespace CriticalFK.F01

theorem circleMirror_pt_outside {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    circleMirror (pt z) ∉ sphereClosedDisk := by
  have h := mem_image_of_mem circleMirror (mem_image_of_mem pt hz)
  change circleMirror (pt z) ∈ circleMirror '' sphereDisk at h
  rw [circleMirror_disk] at h
  exact h

theorem diskFold_mirror_pt {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskFold (circleMirror (pt z)) = z := by
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with hi | he
  · apply OnePoint.coe_injective
    change pt (diskFold (circleMirror (pt z))) = pt z
    rw [pt_diskFold, sphereFold_of_not_mem (circleMirror_pt_outside (mem_ball_zero_iff.mpr hi)),
      circleMirror_involutive (pt z)]
  · rw [circleMirror_fixed he, diskFold_pt hz]

theorem doubleSource_eq_union (W : Set ℂ) :
    doubleSource W = pt '' (closedBall (0 : ℂ) 1 ∩ W) ∪
      circleMirror '' (pt '' (closedBall (0 : ℂ) 1 ∩ W)) := by
  ext x
  constructor
  · intro hx
    by_cases hk : x ∈ sphereClosedDisk
    · exact Or.inl ⟨diskFold x, ⟨diskFold_mem x, hx⟩, (pt_diskFold x).trans (sphereFold_of_mem hk)⟩
    · refine Or.inr ⟨pt (diskFold x), ⟨diskFold x, ⟨diskFold_mem x, hx⟩, rfl⟩, ?_⟩
      rw [pt_diskFold, sphereFold_of_not_mem hk, circleMirror_involutive x]
  · rintro (⟨z, hz, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · change diskFold (pt z) ∈ W
      rw [diskFold_pt hz.1]
      exact hz.2
    · change diskFold (circleMirror (pt z)) ∈ W
      rw [diskFold_mirror_pt hz.1]
      exact hz.2

theorem doubleSource_connected {W : Set ℂ}
    (hc : IsConnected (closedBall (0 : ℂ) 1 ∩ W))
    (hb : (sphere (0 : ℂ) 1 ∩ W).Nonempty) : IsConnected (doubleSource W) := by
  rw [doubleSource_eq_union]
  have hu := hc.image pt OnePoint.continuous_coe.continuousOn
  refine hu.union ?_ (hu.image circleMirror circleMirror.continuous.continuousOn)
  obtain ⟨z, hz, hzW⟩ := hb
  exact ⟨pt z, ⟨z, ⟨sphere_subset_closedBall hz, hzW⟩, rfl⟩,
    ⟨pt z, ⟨z, ⟨sphere_subset_closedBall hz, hzW⟩, rfl⟩,
      circleMirror_fixed (mem_sphere_zero_iff_norm.mp hz)⟩⟩

theorem doubledMap_mirror_pt {W : Set ℂ} {g : ℂ → ℂ}
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 ∩ W) :
    doubledMap g (circleMirror (pt z)) = circleMirror (pt (g z)) := by
  rcases (mem_closedBall_zero_iff.mp hz.1).lt_or_eq with hi | he
  · rw [doubledMap_lower _ (circleMirror_pt_outside (mem_ball_zero_iff.mpr hi)), diskFold_mirror_pt hz.1]
  · rw [circleMirror_fixed he, doubledMap_pt _ hz.1, circleMirror_fixed (hb z hz.2 he)]

theorem doubledMap_image {W : Set ℂ} {g : ℂ → ℂ}
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1) :
    doubledMap g '' doubleSource W = pt '' (g '' (closedBall (0 : ℂ) 1 ∩ W)) ∪
      circleMirror '' (pt '' (g '' (closedBall (0 : ℂ) 1 ∩ W))) := by
  rw [doubleSource_eq_union, image_union]
  congr 1
  · rw [image_image, image_image]
    exact image_congr (fun z hz => doubledMap_pt g hz.1)
  · simp only [image_image]
    exact image_congr (fun z hz => doubledMap_mirror_pt hb hz)

end CriticalFK.F01
