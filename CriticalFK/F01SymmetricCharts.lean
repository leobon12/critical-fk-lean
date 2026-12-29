import CriticalFK.F01SphereReflection
import CriticalFK.F01SphericalPartial
import CriticalFK.F01DoubledSymmetry

/-! Transition maps of symmetric spherical charts are determined analytically
by their restrictions to the original half of the double. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)
open QLE.StatementC

namespace CriticalFK.F01

structure IsSymmetricChart (c : OpenPartialHomeomorph Sph Sph) : Prop where
  source_mirror : MapsTo circleMirror c.source c.source
  mirror : ∀ x ∈ c.source, c (circleMirror x) = circleMirror (c x)
  disk_iff : ∀ x ∈ c.source, c x ∈ sphereDisk ↔ x ∈ sphereDisk

theorem IsSymmetricChart.target_mirror {c : OpenPartialHomeomorph Sph Sph}
    (hc : IsSymmetricChart c) : MapsTo circleMirror c.target c.target := by
  intro z hz
  have hm := c.map_source (hc.source_mirror (c.map_target hz))
  rwa [hc.mirror _ (c.map_target hz), c.right_inv hz] at hm

theorem IsSymmetricChart.symm_mirror {c : OpenPartialHomeomorph Sph Sph}
    (hc : IsSymmetricChart c) {z : Sph} (hz : z ∈ c.target) :
    c.symm (circleMirror z) = circleMirror (c.symm z) := by
  apply c.injOn (c.map_target (hc.target_mirror hz)) (hc.source_mirror (c.map_target hz))
  rw [c.right_inv (hc.target_mirror hz), hc.mirror _ (c.map_target hz), c.right_inv hz]

theorem symmetric_transition_holomorphic (c d : OpenPartialHomeomorph Sph Sph)
    (hc : IsSymmetricChart c) (hd : IsSymmetricChart d)
    (hinner : ∀ z : ℂ, pt z ∈ c.target ∩ c.symm ⁻¹' d.source → ‖z‖ < 1 →
      DifferentiableAt ℂ (fun w => value (d (c.symm (pt w)))) z) :
    ∀ z ∈ c.target ∩ c.symm ⁻¹' d.source, HolomorphicAt (fun w => d (c.symm w)) z := by
  let U := c.target ∩ c.symm ⁻¹' d.source
  have hU : IsOpen U := c.continuousOn_symm.isOpen_inter_preimage c.open_target d.open_source
  have hmirror : MapsTo circleMirror U U := by
    intro z hz
    refine ⟨hc.target_mirror hz.1, ?_⟩
    change c.symm (circleMirror z) ∈ d.source
    rw [hc.symm_mirror hz.1]
    exact hd.source_mirror hz.2
  have hcont : ContinuousOn (fun w => d (c.symm w)) U :=
    d.continuousOn.comp (c.continuousOn_symm.mono inter_subset_left) (fun _ hz => hz.2)
  have hinj : InjOn (fun w => d (c.symm w)) U := by
    intro z hz w hw he
    exact c.symm.injOn hz.1 hw.1 (d.injOn hz.2 hw.2 he)
  apply holomorphic_spherical_reflection hU hmirror hcont hinj
  · intro z hz
    rw [hc.symm_mirror hz.1, hd.mirror _ hz.2]
  · intro z hz
    have hx : c.symm z ∈ sphereDisk := by
      apply (hc.disk_iff _ (c.map_target hz.1.1)).mp
      rw [c.right_inv hz.1.1]
      exact hz.2
    exact (hd.disk_iff _ hz.1.2).mpr hx
  · exact hinner

theorem doubledMap_disk_iff {W : Set ℂ} {g : ℂ → ℂ}
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1)
    (hs : MapsTo g (ball (0 : ℂ) 1 ∩ W) (ball 0 1))
    {x : Sph} (hx : x ∈ doubleSource W) :
    doubledMap g x ∈ sphereDisk ↔ x ∈ sphereDisk := by
  by_cases hk : x ∈ sphereClosedDisk
  · obtain ⟨z, hz, rfl⟩ := hk
    have hzW : z ∈ W := by change diskFold (pt z) ∈ W at hx; rwa [diskFold_pt hz] at hx
    rw [doubledMap_pt _ hz]
    have hmem (w : ℂ) : pt w ∈ sphereDisk ↔ w ∈ ball (0 : ℂ) 1 := by
      exact (show Function.Injective pt from OnePoint.coe_injective).mem_set_image
    rw [hmem, hmem]
    constructor
    · intro hgz
      by_contra hn
      have he : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz)
        (le_of_not_gt (fun h => hn (mem_ball_zero_iff.mpr h)))
      exact (mem_ball_zero_iff.mp hgz).ne (hb z hzW he)
    · intro hzi
      exact hs ⟨hzi, hzW⟩
  · have hn : x ∉ sphereDisk := fun hd => hk (sphereDisk_subset_closedDisk hd)
    rw [iff_false_right hn, doubledMap_lower _ hk]
    have hz : g (diskFold x) ∈ ball (0 : ℂ) 1 :=
      hs ⟨mem_ball_zero_iff.mpr (diskFold_lt_of_outside hk), hx⟩
    exact fun h => circleMirror_pt_outside hz (sphereDisk_subset_closedDisk h)

theorem doubledMap_symmetric_chart {W : Set ℂ} (hW : IsOpen W) {g : ℂ → ℂ}
    (hc : ContinuousOn g (closedBall (0 : ℂ) 1 ∩ W))
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1)
    (hi : InjOn g (closedBall (0 : ℂ) 1 ∩ W))
    (hm : MapsTo g (closedBall (0 : ℂ) 1 ∩ W) (closedBall 0 1))
    (hs : MapsTo g (ball (0 : ℂ) 1 ∩ W) (ball 0 1)) :
    IsSymmetricChart (sphericalPartial (doubleSource_open hW)
      (doubledMap_continuous hc hb) (doubledMap_injOn hi hm hs)) :=
  ⟨doubleSource_mirror W, fun _ hx => doubledMap_mirror hb hx,
    fun _ hx => doubledMap_disk_iff hb hs hx⟩

end CriticalFK.F01
