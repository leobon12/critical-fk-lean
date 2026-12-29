import CriticalFK.F01DoubledTopology

/-! The involution on the double is respected by its cell coordinates. -/
noncomputable section
open Set Metric
open IGBlueprint (Sph pt)

namespace CriticalFK.F01

theorem diskFold_mirror (x : Sph) : diskFold (circleMirror x) = diskFold x := by
  by_cases hx : x ∈ sphereClosedDisk
  · have he : x = pt (diskFold x) := ((pt_diskFold x).trans (sphereFold_of_mem hx)).symm
    conv_lhs => rw [he]
    exact diskFold_mirror_pt (diskFold_mem x)
  · have he : circleMirror x = pt (diskFold x) :=
      ((pt_diskFold x).trans (sphereFold_of_not_mem hx)).symm
    rw [he, diskFold_pt (diskFold_mem x)]

theorem doubleSource_mirror (W : Set ℂ) : MapsTo circleMirror (doubleSource W) (doubleSource W) := by
  intro x hx
  change diskFold (circleMirror x) ∈ W
  rwa [diskFold_mirror]

theorem doubledMap_mirror {W : Set ℂ} {g : ℂ → ℂ}
    (hb : ∀ z ∈ W, ‖z‖ = 1 → ‖g z‖ = 1) {x : Sph} (hx : x ∈ doubleSource W) :
    doubledMap g (circleMirror x) = circleMirror (doubledMap g x) := by
  rw [doubleSource_eq_union] at hx
  rcases hx with ⟨z, hz, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · rw [doubledMap_mirror_pt hb hz, doubledMap_pt _ hz.1]
  · rw [circleMirror_involutive (pt z), doubledMap_pt _ hz.1,
      doubledMap_mirror_pt hb hz, circleMirror_involutive (pt (g z))]

end CriticalFK.F01
