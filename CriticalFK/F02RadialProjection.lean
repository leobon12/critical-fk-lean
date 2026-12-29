import CriticalFK.F02DomainPrimitives
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.MetricSpace.Thickening

/-! Radial projection onto the unit circle decreases distance from every
point of the closed unit disc. It will make analytic continuation patches
compatible by the identity theorem. -/

noncomputable section
open Complex Set Metric
namespace CriticalFK.F02

def unitProjection (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem norm_unitProjection {z : ℂ} (hz : z ≠ 0) : ‖unitProjection z‖ = 1 := by
  simp [unitProjection, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z), norm_ne_zero_iff.mpr hz]

theorem unitProjection_dist_self {z : ℂ} (hz : 1 ≤ ‖z‖) :
    dist (unitProjection z) z = ‖z‖-1 := by
  have hn : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have he : unitProjection z-z = (((‖z‖)⁻¹-1 : ℝ) : ℂ)*z := by
    simp only [unitProjection, ofReal_sub, ofReal_inv, ofReal_one]; ring
  rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hz))]
  field_simp
  ring

theorem unitProjection_dist_le {z x : ℂ} (hz : 1 ≤ ‖z‖) (hx : ‖x‖ ≤ 1) :
    dist (unitProjection z) x ≤ dist z x := by
  have hn : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hu := norm_unitProjection (norm_pos_iff.mp hn)
  let u := unitProjection z
  change ‖u‖ = 1 at hu
  have hnc : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have hzu : z = (‖z‖ : ℂ)*u := by dsimp [u, unitProjection]; field_simp
  have hx2 : x.re^2+x.im^2 ≤ 1 := by
    nlinarith [norm_nonneg x, show ‖x‖^2 = x.re^2+x.im^2 by
      rw [Complex.sq_norm, normSq_apply]; ring]
  have hu2 : u.re^2+u.im^2 = 1 := by
    nlinarith [show ‖u‖^2 = u.re^2+u.im^2 by rw [Complex.sq_norm, normSq_apply]; ring]
  have hdot : u.re*x.re+u.im*x.im ≤ 1 := by
    nlinarith [sq_nonneg (u.re-x.re), sq_nonneg (u.im-x.im)]
  have hdiff := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ ‖z‖+1-2*(u.re*x.re+u.im*x.im) by linarith)
  have hzx : dist z x ^ 2 =
      ‖z‖^2*(u.re^2+u.im^2)-2*‖z‖*(u.re*x.re+u.im*x.im)+(x.re^2+x.im^2) := by
    rw [dist_eq_norm, Complex.sq_norm]
    conv_lhs => rw [hzu]
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, zero_add, add_zero]
    ring
  have hux : dist u x ^ 2 =
      (u.re^2+u.im^2)-2*(u.re*x.re+u.im*x.im)+(x.re^2+x.im^2) := by
    rw [dist_eq_norm, Complex.sq_norm]
    simp only [normSq_apply, sub_re, sub_im]
    ring
  change dist u x ≤ dist z x
  nlinarith [dist_nonneg (x := u) (y := x), dist_nonneg (x := z) (y := x)]

theorem unitProjection_mem_ball {z x : ℂ} {r : ℝ}
    (hz : 1 ≤ ‖z‖) (hx : ‖x‖ ≤ 1) (h : z ∈ ball x r) :
    unitProjection z ∈ ball x r :=
  (unitProjection_dist_le hz hx).trans_lt h

theorem unitProjection_mem_convex {U : Set ℂ} (hU : Convex ℝ U) (h0 : 0 ∈ U)
    {z : ℂ} (hz : z ∈ U) (hn : 1 ≤ ‖z‖) : unitProjection z ∈ U := by
  have ht : (‖z‖)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (norm_nonneg _), inv_le_one_of_one_le₀ hn⟩
  have hh := hU h0 hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)
  simpa only [smul_zero, zero_add, real_smul, ofReal_inv, div_eq_inv_mul, unitProjection] using hh

theorem open_inter_meets_unitBall {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hUr : ∀ z ∈ U, 1 ≤ ‖z‖ → unitProjection z ∈ U)
    (hVr : ∀ z ∈ V, 1 ≤ ‖z‖ → unitProjection z ∈ V)
    (hne : (U ∩ V).Nonempty) : (U ∩ V ∩ ball (0 : ℂ) 1).Nonempty := by
  obtain ⟨z, hzU, hzV⟩ := hne
  by_cases hz : ‖z‖ < 1
  · exact ⟨z, ⟨hzU, hzV⟩, by simpa using hz⟩
  · have hn : 1 ≤ ‖z‖ := le_of_not_gt hz
    have hp : unitProjection z ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
      simp only [mem_closedBall, dist_zero_right,
        norm_unitProjection (norm_pos_iff.mp (zero_lt_one.trans_le hn)), le_refl]
    have hm : U ∩ V ∈ nhds (unitProjection z) :=
      (hU.inter hV).mem_nhds ⟨hUr z hzU hn, hVr z hzV hn⟩
    exact (mem_closure_iff_nhds.mp hp) _ hm

end CriticalFK.F02
