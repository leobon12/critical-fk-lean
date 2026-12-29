import CriticalFK.P38ConformalRadius
import CriticalFK.P25Cell

/-! Conformal radius is intrinsic, monotone, and transforms by the
derivative. These facts let a point branch be read in normalized charts. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance MoT.S05M2
open scoped Classical

namespace CriticalFK.P38

theorem cell_of_disk_bijection {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ}
    (hf : IsConformalBijection f (ball 0 1) V) :
    P25.Cell V (f 0) (Function.invFunOn f (ball 0 1)) f := by
  have hi := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hf
  exact ⟨hV, hi.1, hi.2.mapsTo, hf.1, hf.2.mapsTo,
    fun x hx => hf.2.injOn.leftInvOn_invFunOn hx,
    fun y hy => Function.invFunOn_eq (hf.2.surjOn hy), rfl⟩

theorem pointed_derivative_le {V : Set ℂ} {z : ℂ} {φ f g : ℂ → ℂ}
    (h : P25.Cell V z φ f) (hd : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) V) (h0 : g 0 = z) :
    ‖deriv g 0‖ ≤ ‖deriv f 0‖ := by
  have hz0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hg0 : φ (g 0) = 0 := by rw [h0, h.φ_zero]
  have hchain := (h.dφ.differentiableAt (h.isOpen.mem_nhds (hm hz0))).hasDerivAt.comp 0
    (hd.differentiableAt (isOpen_ball.mem_nhds hz0)).hasDerivAt
  have hb := Complex.norm_deriv_le_one_of_mapsTo_ball (h.dφ.comp hd hm)
    (fun w hw => by rw [show (φ ∘ g) 0 = 0 from hg0]
                    exact ball_subset_closedBall (h.mφ (hm hw))) one_pos
  rw [hchain.deriv, norm_mul, h0] at hb
  have hi : ‖deriv φ z‖ * ‖deriv f 0‖ = 1 := by
    rw [← norm_mul, ← h.zero, h.deriv_mul hz0, norm_one]
  exact (mul_le_mul_iff_right₀ (h.deriv_pos h.mem)).1 (by
    simpa only [mul_comm] using hb.trans_eq hi.symm)

theorem norm_deriv_le_conformalRadius {U : Window} {z : ℂ}
    (h : Disky U z) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (points (cpt U z))) (h0 : f 0 = z) :
    ‖deriv f 0‖ ≤ conformalRadius U z := by
  have hc := cell_of_disk_bijection (cpt U z).isOpen (rmap_norm h).1
  rw [(rmap_norm h).2.1] at hc
  exact pointed_derivative_le hc hd hm h0

theorem conformalRadius_eq_norm_deriv {U : Window} {z : ℂ}
    (h : Disky U z) {f : ℂ → ℂ}
    (hf : IsConformalBijection f (ball 0 1) (points (cpt U z))) (h0 : f 0 = z) :
    conformalRadius U z = ‖deriv f 0‖ := by
  apply le_antisymm
  · have hc := cell_of_disk_bijection (cpt U z).isOpen hf
    rw [h0] at hc
    exact pointed_derivative_le hc (rmap_norm h).1.1 (rmap_norm h).1.2.mapsTo
      (rmap_norm h).2.1
  · exact norm_deriv_le_conformalRadius h hf.1 hf.2.mapsTo h0

theorem conformalRadius_mono {U V : Window} {z : ℂ}
    (hU : Disky U z) (hV : Disky V z) (hUV : U ≤ V) :
    conformalRadius U z ≤ conformalRadius V z := by
  exact norm_deriv_le_conformalRadius hV (rmap_norm hU).1.1
    (fun w hw => connectedComponentIn_mono z hUV ((rmap_norm hU).1.2.mapsTo hw))
    (rmap_norm hU).2.1

theorem conformalRadius_conformal {U V : Window}
    (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {f : ℂ → ℂ}
    (hf : IsConformalBijection f (points U) (points V)) {z : ℂ} (hz : z ∈ points U) :
    conformalRadius V (f z) = ‖deriv f z‖ * conformalRadius U z := by
  have hu := boundedDisk_disky hU hz
  have hv := boundedDisk_disky hV (hf.2.mapsTo hz)
  have hr : IsConformalBijection (rmap U z) (ball 0 1) (points U) := by
    simpa only [boundedDisk_component hU hz] using (rmap_norm hu).1
  have hc : IsConformalBijection (f ∘ rmap U z) (ball 0 1)
      (points (cpt V (f z))) := by
    rw [boundedDisk_component hV (hf.2.mapsTo hz)]
    exact ⟨hf.1.comp hr.1 hr.2.mapsTo, hf.2.comp hr.2⟩
  rw [conformalRadius_eq_norm_deriv hv hc (by simp only [Function.comp_apply,
    (rmap_norm hu).2.1])]
  have hdf := (hf.1.differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt
  have hdr := (hr.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  rw [← (rmap_norm hu).2.1] at hdf
  rw [(hdf.comp 0 hdr).deriv, norm_mul, (rmap_norm hu).2.1]
  rfl

theorem conformalRadius_le_of_subset_ball {U : Window} {z : ℂ}
    (h : Disky U z) {r : ℝ} (hb : points (cpt U z) ⊆ ball z r) :
    conformalRadius U z ≤ r := by
  have hf := (rmap_norm h).1
  have he := Complex.norm_deriv_le_div_of_mapsTo_ball hf.1
    (fun w hw => by rw [(rmap_norm h).2.1]
                    exact ball_subset_closedBall (hb (hf.2.mapsTo hw))) one_pos
  simpa only [div_one, conformalRadius] using he

#print axioms conformalRadius_mono
#print axioms conformalRadius_conformal
#print axioms conformalRadius_le_of_subset_ball

end CriticalFK.P38
