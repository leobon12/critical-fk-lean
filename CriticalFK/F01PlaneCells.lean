import CriticalFK.F01DiskCells

/-! Peripheral cells before choosing a disk parameterization of the large cell. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt)

namespace CriticalFK.F01

structure PlaneCell (B : Set ℂ) where
  closed : Set ℂ
  cut : Set ℂ
  region : Set ℂ
  open_region : IsOpen region
  subset : closed ⊆ B
  convex : Convex ℝ closed
  compact : IsCompact closed
  interior_nonempty : (interior closed).Nonempty
  interior_eq : interior closed = interior B ∩ region
  cut_subset : cut ⊆ closed
  gap : closed \ cut = B ∩ region
  cut_compact : IsCompact cut
  cut_connected : IsConnected cut
  cut_nontrivial : cut.Nontrivial
  peripheral_connected : IsConnected (B ∩ region)
  boundary_nonempty : (frontier B ∩ region).Nonempty

def PlaneCell.toDisk {B : Set ℂ} (C : PlaneCell B) (E : ℂ ≃ₜ ℂ)
    (hEK : E '' B = closedBall 0 1) (hEF : E '' frontier B = sphere 0 1) : DiskCell where
  closed := E '' C.closed
  cut := E '' C.cut
  region := E '' C.region
  open_region := E.isOpenMap _ C.open_region
  subset_disk := hEK ▸ image_mono C.subset
  cut_subset := image_mono C.cut_subset
  gap := by rw [← image_sdiff E.injective, C.gap, image_inter E.injective, hEK]
  cut_compact := C.cut_compact.image E.continuous
  cut_connected := C.cut_connected.image E E.continuous.continuousOn
  cut_nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := C.cut_nontrivial
    exact ⟨E x, mem_image_of_mem E hx, E y, mem_image_of_mem E hy, fun he => hxy (E.injective he)⟩
  peripheral_connected := by
    have h := C.peripheral_connected.image E E.continuous.continuousOn
    rwa [image_inter E.injective, hEK] at h
  boundary_nonempty := by
    have h := C.boundary_nonempty.image E
    rwa [image_inter E.injective, hEF] at h

theorem PlaneCell.toDisk_interior {B : Set ℂ} (C : PlaneCell B) (E : ℂ ≃ₜ ℂ)
    (hEB : E '' interior B = ball 0 1)
    (hEK : E '' B = closedBall 0 1) (hEF : E '' frontier B = sphere 0 1) :
    ball (0 : ℂ) 1 ∩ (C.toDisk E hEK hEF).region = E '' interior C.closed := by
  change ball (0 : ℂ) 1 ∩ E '' C.region = E '' interior C.closed
  rw [C.interior_eq, image_inter E.injective, hEB]

theorem diskParameter_change {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ Sph) (E : ℂ ≃ₜ ℂ) (z : ℂ) :
    diskParameter (T.trans E.onePointCongr) (E z) = diskParameter T z := by
  change T.symm (E.onePointCongr.symm (pt (E z))) = T.symm (pt z)
  congr 1
  change OnePoint.map E.symm (pt (E z)) = pt z
  change pt (E.symm (E z)) = pt z
  rw [E.symm_apply_apply]

theorem diskParameter_change_image {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ Sph) (E : ℂ ≃ₜ ℂ) (V : Set ℂ) :
    diskParameter (T.trans E.onePointCongr) '' (E '' V) = diskParameter T '' V := by
  rw [image_image]
  exact image_congr (fun z _ => diskParameter_change T E z)

end CriticalFK.F01
