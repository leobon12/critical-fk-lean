import CriticalFK.P612CircleRotation
import CriticalFK.P91Length

/-! P612: assembling the overlap comparison into covariance on the whole circle. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical Real
namespace CriticalFK.P612
open S49 P603 S04

theorem ae_angle_patches {ν : Measure ℂ} (c : ℝ)
    (hs : ν boundaryCircleᶜ = 0) (hn : ∀ z, ν {z} = 0) :
    ∀ᵐ z ∂ν, z ∈ ⋃ n : ℤ, anglePatch c n := by
  have h0 : E (c : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have h1 : ∀ᵐ z ∂ν, z ∈ boundaryCircle := by rw [ae_iff]; exact hs
  have h2 : ∀ᵐ z ∂ν, z ≠ -1 := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using hn _
  have h3 : ∀ᵐ z ∂ν, z ≠ -(E c)⁻¹ := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using hn _
  filter_upwards [h1, h2, h3] with z hz hz1 hz2
  apply angle_patches_cover c hz hz1
  intro he
  apply hz2
  apply mul_left_cancel₀ h0
  rw [he, mul_neg, mul_inv_cancel₀ h0]

theorem circle_rotation (h : PField) (c : ℝ)
    (hp : 0 < perim 2 h) (hp' : 0 < perim 2 (chg 2 pWin (fun z => E c * z) h))
    (H : CircleLength (circleLen 2 h) (perim 2 h).toReal)
    (H' : CircleLength (circleLen 2 (chg 2 pWin (fun z => E c * z) h))
      (perim 2 (chg 2 pWin (fun z => E c * z) h)).toReal) :
    circleLen 2 (chg 2 pWin (fun z => E c * z) h) =
      (circleLen 2 h).map (fun z => (E c)⁻¹ * z) := by
  let ν := (circleLen 2 h).map (fun z => (E c)⁻¹ * z)
  have hc : E (c : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hs : ν boundaryCircleᶜ = 0 := by
    rw [Measure.map_apply (by fun_prop) P91.measurableSet_circle.compl]
    have he : (fun z : ℂ => (E c)⁻¹ * z) ⁻¹' boundaryCircleᶜ = boundaryCircleᶜ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, boundaryCircle, mem_setOf_eq,
        norm_mul, norm_inv, norm_Er, inv_one, one_mul]
    rw [he]
    exact H.1
  have hn (z : ℂ) : ν {z} = 0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
    have he : (fun w : ℂ => (E c)⁻¹ * w) ⁻¹' {z} = {E c * z} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hw
        rw [← hw, mul_inv_cancel_left₀ hc]
      · rintro rfl
        exact inv_mul_cancel_left₀ hc z
    rw [he]
    exact H.2.2.1 _
  change circleLen 2 (chg 2 pWin (fun z => E c * z) h) = ν
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_angle_patches c H'.1 H'.2.2.1),
    ← Measure.restrict_eq_self_of_ae_mem (ae_angle_patches c hs hn)]
  exact Measure.restrict_iUnion_congr.2 (fun n => circle_rotation_patch h c n hp hp')

theorem circle_rotation_push {h : PField} {a : ℂ} (ha : ‖a‖ = 1)
    (hp : 0 < perim 2 h) (hp' : 0 < perim 2 (chg 2 pWin (fun z => a * z) h))
    (H : CircleLength (circleLen 2 h) (perim 2 h).toReal)
    (H' : CircleLength (circleLen 2 (chg 2 pWin (fun z => a * z) h))
      (perim 2 (chg 2 pWin (fun z => a * z) h)).toReal) :
    (circleLen 2 (chg 2 pWin (fun z => a * z) h)).map (fun z => a * z) = circleLen 2 h := by
  have he : E (a.arg : ℂ) = a := by
    simpa only [ha, Complex.ofReal_one, one_mul, E, mul_comm Complex.I] using
      Complex.norm_mul_exp_arg_mul_I a
  have hc := circle_rotation h a.arg (by simpa only [he] using hp)
    (by simpa only [he] using hp') H (by simpa only [he] using H')
  rw [he] at hc
  rw [hc, Measure.map_map (by fun_prop) (by fun_prop)]
  have hn : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; norm_num)
  simpa only [Function.comp_def, mul_inv_cancel_left₀ hn, Measure.map_id']

end CriticalFK.P612
