import CriticalFK.F01SphereFold
import CriticalFK.F01SphereDomain

/-! Doubling a disk coordinate along the portion of its boundary on the
outer circle. Strict inside/outside separation preserves injectivity. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt)

namespace CriticalFK.F01

def doubleSource (W : Set ℂ) : Set Sph := diskFold ⁻¹' W

theorem doubleSource_open {W : Set ℂ} (hW : IsOpen W) : IsOpen (doubleSource W) :=
  hW.preimage diskFold_continuous

def doubledMap (g : ℂ → ℂ) (x : Sph) : Sph := by
  classical
  exact if x ∈ sphereClosedDisk then pt (g (diskFold x))
    else circleMirror (pt (g (diskFold x)))

theorem doubledMap_upper (g : ℂ → ℂ) {x : Sph} (hx : x ∈ sphereClosedDisk) :
    doubledMap g x = pt (g (diskFold x)) := by simp only [doubledMap, if_pos hx]

theorem doubledMap_lower (g : ℂ → ℂ) {x : Sph} (hx : x ∉ sphereClosedDisk) :
    doubledMap g x = circleMirror (pt (g (diskFold x))) := by simp only [doubledMap, if_neg hx]

theorem doubledMap_pt (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    doubledMap g (pt z) = pt (g z) := by
  rw [doubledMap_upper _ (mem_image_of_mem pt hz), diskFold_pt hz]

theorem diskFold_frontier_norm {x : Sph} (hx : x ∈ frontier sphereClosedDisk) : ‖diskFold x‖ = 1 := by
  have hk : x ∈ sphereClosedDisk := sphereClosedDisk_closed.closure_eq ▸ hx.1
  have hn : x ∉ sphereDisk := fun h => hx.2
    (interior_maximal sphereDisk_subset_closedDisk sphereDisk_open h)
  obtain ⟨z, hz, rfl⟩ := sphereClosedDisk_boundary hk hn
  rw [diskFold_pt (mem_closedBall_zero_iff.mpr hz.le)]
  exact hz

theorem doubledMap_continuous {W : Set ℂ} {g : ℂ → ℂ}
    (hc : ContinuousOn g (closedBall (0 : ℂ) 1 ∩ W))
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1) :
    ContinuousOn (doubledMap g) (doubleSource W) := by
  classical
  have hg : ContinuousOn (fun x => pt (g (diskFold x))) (doubleSource W) :=
    OnePoint.continuous_coe.comp_continuousOn
      (hc.comp diskFold_continuous.continuousOn (fun x hx => ⟨diskFold_mem x, hx⟩))
  unfold doubledMap
  apply ContinuousOn.if
  · intro x hx
    exact (circleMirror_fixed (hb _ hx.1 (diskFold_frontier_norm hx.2))).symm
  · exact hg.mono inter_subset_left
  · exact (circleMirror.continuous.comp_continuousOn hg).mono inter_subset_left

theorem doubledMap_injOn {W : Set ℂ} {g : ℂ → ℂ}
    (hi : InjOn g (closedBall (0 : ℂ) 1 ∩ W))
    (hm : MapsTo g (closedBall (0 : ℂ) 1 ∩ W) (closedBall 0 1))
    (hs : MapsTo g (ball (0 : ℂ) 1 ∩ W) (ball 0 1)) :
    InjOn (doubledMap g) (doubleSource W) := by
  have hupper {x : Sph} (hx : x ∈ doubleSource W) (hk : x ∈ sphereClosedDisk) :
      doubledMap g x ∈ sphereClosedDisk := by
    rw [doubledMap_upper _ hk]
    exact mem_image_of_mem pt (hm ⟨diskFold_mem x, hx⟩)
  have hlower {x : Sph} (hx : x ∈ doubleSource W) (hk : x ∉ sphereClosedDisk) :
      doubledMap g x ∉ sphereClosedDisk := by
    rw [doubledMap_lower _ hk]
    have hb : pt (g (diskFold x)) ∈ sphereDisk :=
      mem_image_of_mem pt (hs ⟨mem_ball_zero_iff.mpr (diskFold_lt_of_outside hk), hx⟩)
    have him := mem_image_of_mem circleMirror hb
    rw [circleMirror_disk] at him
    exact him
  intro x hx y hy he
  by_cases hxk : x ∈ sphereClosedDisk <;> by_cases hyk : y ∈ sphereClosedDisk
  · rw [doubledMap_upper _ hxk, doubledMap_upper _ hyk] at he
    exact diskFold_injOn_closedDisk hxk hyk
      (hi ⟨diskFold_mem x, hx⟩ ⟨diskFold_mem y, hy⟩ (OnePoint.coe_injective he))
  · exact (hlower hy hyk (he ▸ hupper hx hxk)).elim
  · exact (hlower hx hxk (he.symm ▸ hupper hy hyk)).elim
  · rw [doubledMap_lower _ hxk, doubledMap_lower _ hyk] at he
    exact diskFold_injOn_exterior hxk hyk
      (hi ⟨diskFold_mem x, hx⟩ ⟨diskFold_mem y, hy⟩
        (OnePoint.coe_injective (circleMirror.injective he)))

theorem doubledMap_open_image {W : Set ℂ} (hW : IsOpen W) {g : ℂ → ℂ}
    (hc : ContinuousOn g (closedBall (0 : ℂ) 1 ∩ W))
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1)
    (hi : InjOn g (closedBall (0 : ℂ) 1 ∩ W))
    (hm : MapsTo g (closedBall (0 : ℂ) 1 ∩ W) (closedBall 0 1))
    (hs : MapsTo g (ball (0 : ℂ) 1 ∩ W) (ball 0 1)) :
    IsOpen (doubledMap g '' doubleSource W) :=
  isOpen_spherical_image (doubleSource_open hW) (doubledMap_continuous hc hb)
    (doubledMap_injOn hi hm hs)

end CriticalFK.F01
