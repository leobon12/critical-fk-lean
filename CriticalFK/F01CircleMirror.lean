import CriticalFK.F01ExteriorModel
import CriticalFK.F01CircleReflection

/-! Reflection of the Riemann sphere in the unit circle. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole)
open IGBlueprint.Lib.SphereTopology (invertHomeo invert_pt_of_ne invert_pt_zero invert_pole)
open IGBlueprint.Lib.N74_1Collar (rf norm_rf rf_rf rf_of_norm_one)

namespace CriticalFK.F01

def circleMirror : Sph ≃ₜ Sph := Complex.conjCLE.toHomeomorph.onePointCongr.trans invertHomeo

theorem circleMirror_pt {z : ℂ} (hz : z ≠ 0) : circleMirror (pt z) = pt (rf z) := by
  change invertHomeo (pt (starRingEnd ℂ z)) = pt (rf z)
  exact invert_pt_of_ne ((map_ne_zero (starRingEnd ℂ)).mpr hz)

theorem circleMirror_zero : circleMirror (pt 0) = pole := by
  change invertHomeo (pt (starRingEnd ℂ 0)) = pole
  rw [map_zero]
  exact invert_pt_zero

theorem circleMirror_pole : circleMirror pole = pt 0 := invert_pole

theorem circleMirror_involutive : Function.Involutive circleMirror := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    change circleMirror (circleMirror pole) = pole
    rw [circleMirror_pole, circleMirror_zero]
  | coe z =>
    change circleMirror (circleMirror (pt z)) = pt z
    by_cases hz : z = 0
    · subst z; rw [circleMirror_zero, circleMirror_pole]
    · rw [circleMirror_pt hz, circleMirror_pt (by
        intro he
        have := congrArg rf he
        rw [rf_rf] at this
        exact hz (by simpa [rf] using this)), rf_rf]

theorem circleMirror_fixed {z : ℂ} (hz : ‖z‖ = 1) : circleMirror (pt z) = pt z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  rw [circleMirror_pt hz0, rf_of_norm_one hz]

def sphereDisk : Set Sph := pt '' ball (0 : ℂ) 1
def sphereClosedDisk : Set Sph := pt '' closedBall (0 : ℂ) 1

theorem sphereDisk_open : IsOpen sphereDisk := OnePoint.isOpenMap_coe _ isOpen_ball

theorem sphereClosedDisk_closed : IsClosed sphereClosedDisk :=
  ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed

theorem circleMirror_disk : circleMirror '' sphereDisk = sphereClosedDiskᶜ := by
  have hc : Complex.conjCLE.toHomeomorph.onePointCongr '' sphereDisk = sphereDisk := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨starRingEnd ℂ w, by simpa using hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨pt (starRingEnd ℂ w), ⟨starRingEnd ℂ w, by simpa using hw, rfl⟩, ?_⟩
      change pt (starRingEnd ℂ (starRingEnd ℂ w)) = pt w
      simp
  change (fun z => invertHomeo (Complex.conjCLE.toHomeomorph.onePointCongr z)) '' sphereDisk = _
  rw [← image_image invertHomeo, hc]
  exact invert_image_openDisk

theorem circleMirror_closedDisk : circleMirror '' sphereClosedDisk = sphereDiskᶜ := by
  have h := congrArg (fun K : Set Sph => circleMirror '' K) circleMirror_disk
  rw [circleMirror.image_compl] at h
  have hid : circleMirror '' (circleMirror '' sphereDisk) = sphereDisk := by
    have hfun : (fun x : Sph => circleMirror (circleMirror x)) = id := funext circleMirror_involutive
    rw [image_image, hfun, image_id]
  rw [hid] at h
  simpa only [compl_compl] using (congrArg (fun K : Set Sph => Kᶜ) h).symm

end CriticalFK.F01
