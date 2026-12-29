import CriticalFK.F01PunctureBound
import CriticalFK.F01Postcompose

/-! An injective holomorphic punctured-disk map extends as an injective spherical map. -/

noncomputable section
open Set Metric Complex Filter Topology
open IGBlueprint (Sph pt pole invert)
open IGBlueprint.Lib.SphereTopology
open QLE.StatementC

namespace CriticalFK.F01

theorem univalent_puncture_spherical_extension {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 r \ {0})) (hi : InjOn f (ball 0 r \ {0})) :
    ∃ (δ : ℝ) (F : ℂ → Sph), 0 < δ ∧ δ ≤ r ∧ ContinuousOn F (ball 0 δ) ∧
      InjOn F (ball 0 δ) ∧ (∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → F z = pt (f z)) ∧
      ∀ z ∈ ball (0 : ℂ) δ,
        DifferentiableAt ℂ (fun w => coordNear (F z) (F w)) z := by
  obtain ⟨a, δ, H, hδ, hδr, hHd, hHi, hH⟩ := univalent_puncture_reciprocal_extension hr hd hi
  let M : Sph ≃ₜ Sph := invertHomeo.trans (affineHomeomorph 1 a (by norm_num))
  let F : ℂ → Sph := fun z => M (pt (H z))
  have hMc : IsMobius M := mobius_comp (f := invertHomeo)
    (g := affineHomeomorph 1 a (by norm_num)) invert_mobius
    (affineHomeomorph_mobius 1 a (by norm_num))
  have hcont : ContinuousOn F (ball 0 δ) :=
    M.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn hHd.continuousOn)
  refine ⟨δ, F, hδ, hδr, hcont, ?_, ?_, ?_⟩
  · intro z hz w hw he
    exact hHi hz hw (OnePoint.coe_injective (M.injective he))
  · intro z hz hzne
    obtain ⟨hza, hvalue⟩ := hH z hz hzne
    have hn : f z - a ≠ 0 := sub_ne_zero.mpr hza
    change affineHomeomorph 1 a _ (invert (pt (H z))) = pt (f z)
    rw [hvalue, invert_pt_of_ne (inv_ne_zero hn), inv_inv, affineHomeomorph_pt,
      one_mul, sub_add_cancel]
  · intro z hz
    have hHdz := hHd.differentiableAt (isOpen_ball.mem_nhds hz)
    apply differentiable_coordNear_postcomp
      (OnePoint.continuous_coe.continuousAt.comp hHdz.continuousAt) _ M hMc
    change DifferentiableAt ℂ (fun w => coordNear (pt (H z)) (pt (H w))) z
    have hcoord : (fun w => coordNear (pt (H z)) (pt (H w))) = H := by
      funext w
      rw [coordNear, if_neg (show pt (H z) ≠ pole from OnePoint.coe_ne_infty (H z))]
      rfl
    rw [hcoord]
    exact hHdz

end CriticalFK.F01
