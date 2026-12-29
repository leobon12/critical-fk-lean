import CriticalFK.F01CircleMirror

/-! The sphere as two copies of the closed disk with their circles identified. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01

theorem sphereDisk_subset_closedDisk : sphereDisk ⊆ sphereClosedDisk := image_mono ball_subset_closedBall

theorem sphereClosedDisk_not_pole : pole ∉ sphereClosedDisk := by
  rintro ⟨z, _, he⟩
  exact OnePoint.coe_ne_infty z he

theorem circleMirror_mem_disk_of_not_mem_closedDisk {x : Sph} (hx : x ∉ sphereClosedDisk) :
    circleMirror x ∈ sphereDisk := by
  have hx' : x ∈ circleMirror '' sphereDisk := by rw [circleMirror_disk]; exact hx
  obtain ⟨y, hy, he⟩ := hx'
  rw [← he, circleMirror_involutive y]
  exact hy

theorem circleMirror_mem_closedDisk_of_not_mem_disk {x : Sph} (hx : x ∉ sphereDisk) :
    circleMirror x ∈ sphereClosedDisk := by
  have hx' : x ∈ circleMirror '' sphereClosedDisk := by rw [circleMirror_closedDisk]; exact hx
  obtain ⟨y, hy, he⟩ := hx'
  rw [← he, circleMirror_involutive y]
  exact hy

theorem sphereClosedDisk_boundary {x : Sph} (hx : x ∈ sphereClosedDisk) (hn : x ∉ sphereDisk) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ x = pt z := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨z, le_antisymm (mem_closedBall_zero_iff.mp hz) ?_, rfl⟩
  by_contra h
  exact hn ⟨z, mem_ball_zero_iff.mpr (lt_of_not_ge h), rfl⟩

theorem circleMirror_fixed_frontier {x : Sph} (hx : x ∈ frontier sphereClosedDisk) :
    circleMirror x = x := by
  have hk : x ∈ sphereClosedDisk := sphereClosedDisk_closed.closure_eq ▸ hx.1
  have hn : x ∉ sphereDisk := fun h => hx.2
    (interior_maximal sphereDisk_subset_closedDisk sphereDisk_open h)
  obtain ⟨z, hz, rfl⟩ := sphereClosedDisk_boundary hk hn
  exact circleMirror_fixed hz

def sphereFold (x : Sph) : Sph := by
  classical
  exact if x ∈ sphereClosedDisk then x else circleMirror x

theorem sphereFold_of_mem {x : Sph} (hx : x ∈ sphereClosedDisk) : sphereFold x = x := by
  simp only [sphereFold, if_pos hx]

theorem sphereFold_of_not_mem {x : Sph} (hx : x ∉ sphereClosedDisk) :
    sphereFold x = circleMirror x := by simp only [sphereFold, if_neg hx]

theorem sphereFold_continuous : Continuous sphereFold := by
  classical
  exact continuous_id.if (fun x hx => (circleMirror_fixed_frontier hx).symm) circleMirror.continuous

theorem sphereFold_mem (x : Sph) : sphereFold x ∈ sphereClosedDisk := by
  by_cases hx : x ∈ sphereClosedDisk
  · rwa [sphereFold_of_mem hx]
  · rw [sphereFold_of_not_mem hx]
    exact sphereDisk_subset_closedDisk (circleMirror_mem_disk_of_not_mem_closedDisk hx)

def diskFold (x : Sph) : ℂ := value (sphereFold x)

theorem pt_diskFold (x : Sph) : pt (diskFold x) = sphereFold x :=
  MoT.S16C7.pt_value (fun he => sphereClosedDisk_not_pole (he ▸ sphereFold_mem x))

theorem diskFold_mem (x : Sph) : diskFold x ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨z, hz, he⟩ := sphereFold_mem x
  have he' : z = diskFold x := OnePoint.coe_injective (he.trans (pt_diskFold x).symm)
  rwa [← he']

theorem diskFold_continuous : Continuous diskFold := continuous_iff_continuousAt.mpr fun x =>
  (MoT.S16C7.value_cont (fun he => sphereClosedDisk_not_pole (he ▸ sphereFold_mem x))).comp
    sphereFold_continuous.continuousAt

theorem diskFold_pt {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : diskFold (pt z) = z := by
  apply OnePoint.coe_injective
  change pt (diskFold (pt z)) = pt z
  rw [pt_diskFold, sphereFold_of_mem (mem_image_of_mem pt hz)]

theorem diskFold_lt_of_outside {x : Sph} (hx : x ∉ sphereClosedDisk) : ‖diskFold x‖ < 1 := by
  obtain ⟨z, hz, he⟩ := circleMirror_mem_disk_of_not_mem_closedDisk hx
  have he' : pt z = pt (diskFold x) := by rw [pt_diskFold, sphereFold_of_not_mem hx]; exact he
  rwa [← OnePoint.coe_injective he', ← mem_ball_zero_iff]

theorem diskFold_injOn_closedDisk : InjOn diskFold sphereClosedDisk := by
  intro x hx y hy he
  have he' := congrArg pt he
  rwa [pt_diskFold, pt_diskFold, sphereFold_of_mem hx, sphereFold_of_mem hy] at he'

theorem diskFold_injOn_exterior : InjOn diskFold sphereClosedDiskᶜ := by
  intro x hx y hy he
  apply circleMirror.injective
  have he' := congrArg pt he
  rwa [pt_diskFold, pt_diskFold, sphereFold_of_not_mem hx, sphereFold_of_not_mem hy] at he'

end CriticalFK.F01
