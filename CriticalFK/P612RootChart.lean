import CriticalFK.P603Mob
import IGBlueprint.Lib.N34_5FinFra

/-! P612: the interior-mark chart as a homeomorphism of the sphere. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49

def rootPhase (w : ℂ) : ℂ := star w / w

theorem rootPhase_norm {w : ℂ} (hw : w ∈ H) : ‖rootPhase w‖ = 1 := by
  rw [rootPhase, norm_div, norm_star, div_self (norm_ne_zero_iff.2 (P603.w_ne hw))]

theorem rootPhase_ne {w : ℂ} (hw : w ∈ H) : rootPhase w ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [rootPhase_norm hw]; exact one_ne_zero)

def diskChart (w : ℂ) (hw : w ∈ H) : Sph ≃ₜ Sph :=
  Lib.N34_5Fin.rmob w (rootPhase w) hw (rootPhase_ne hw)

def rootChart (w : ℂ) (hw : w ∈ H) : Sph ≃ₜ Sph := (diskChart w hw).symm

theorem diskChart_half {w : ℂ} (hw : w ∈ H) : diskChart w hw '' half = disc :=
  Lib.N34_5Fin.rmob_half hw (rootPhase_norm hw) (rootPhase_ne hw)

theorem rootChart_disc {w : ℂ} (hw : w ∈ H) : rootChart w hw '' disc = half := by
  rw [← diskChart_half hw]
  exact (diskChart w hw).symm_image_image half

theorem rootChart_closed {w : ℂ} (hw : w ∈ H) :
    rootChart w hw '' closure disc = closure half := by
  rw [(rootChart w hw).image_closure, rootChart_disc hw]

theorem rootH_mem {w u : ℂ} (hw : w ∈ H) (hu : ‖u‖ < 1) : rootH w u ∈ H := by
  change 0 < (rootH w u).im
  rw [P603.rootH_im hw (P603.den_ne hw hu)]
  apply div_pos
  · exact mul_pos (mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (P603.w_ne hw))) hw)
      (by nlinarith [norm_nonneg u])
  · exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 (P603.den_ne hw hu))

theorem diskChart_rootH {w u : ℂ} (hw : w ∈ H) (hu : ‖u‖ < 1) :
    diskChart w hw (pt (rootH w u)) = pt u := by
  rw [diskChart, Lib.N34_5Fin.rmob_pt hw (rootPhase_ne hw) (rootH_mem hw hu).le]
  apply congrArg pt
  have hden := P603.den_ne hw hu
  have hw0 := P603.w_ne hw
  have hbw := star_ne_zero.2 hw0
  have hww := Lib.N34_5FinDsk.conj_ne hw
  unfold rootPhase Lib.N34_5FinDsk.mob rootH
  change star w / w * ((w * star w * (1-u) / P603.den w u - w) /
    (w * star w * (1-u) / P603.den w u - star w)) = u
  have he : w * star w * (1-u) / P603.den w u - star w =
      star w * (w-star w) / P603.den w u := by
    rw [div_sub' hden]
    congr 1
    unfold P603.den
    ring
  rw [he]
  field_simp [hw0, hbw, hww, hden]
  unfold P603.den
  ring

theorem rootChart_pt {w u : ℂ} (hw : w ∈ H) (hu : ‖u‖ < 1) :
    rootChart w hw (pt u) = pt (rootH w u) := by
  apply (diskChart w hw).injective
  rw [rootChart, Homeomorph.apply_symm_apply, diskChart_rootH hw hu]

theorem rootChart_zero {w : ℂ} (hw : w ∈ H) : rootChart w hw (pt 0) = pt w := by
  rw [rootChart_pt hw (by simp)]
  congr 1
  change w * star w * (1-0) / (star w-w*0) = w
  simp only [sub_zero, mul_one, mul_zero]
  exact mul_div_cancel_right₀ w (star_ne_zero.2 (P603.w_ne hw))

theorem rootChart_one {w : ℂ} (hw : w ∈ H) : rootChart w hw (pt 1) = pt 0 := by
  apply (diskChart w hw).injective
  rw [rootChart, Homeomorph.apply_symm_apply]
  rw [diskChart, Lib.N34_5Fin.rmob_pt hw (rootPhase_ne hw) (by simp)]
  congr 1
  unfold rootPhase Lib.N34_5FinDsk.mob
  field_simp [P603.w_ne hw, star_ne_zero.2 (P603.w_ne hw)]
  change w * (0-star w) = star w * (0-w)
  ring

end CriticalFK.P612
