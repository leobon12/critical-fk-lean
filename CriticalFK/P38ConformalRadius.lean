import CriticalFK.P38BoundaryChart
import IGBlueprint.Lib.N39_2FinPtKoe

/-! The conformal radius of the component containing a marked point.
The measurable version uses the normalized maps already constructed in M2.
The bounds below apply before any random-domain stopping argument. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open MoT.S05M2

def conformalRadius (U : Window) (z : ℂ) : ℝ := ‖deriv (rmap U z) 0‖

theorem measurable_conformalRadius :
    Measurable (fun p : Window × ℂ => conformalRadius p.1 p.2) := by
  have hm := (meas_deriv_rmap' 1).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℂ))))
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  simpa only [Function.comp_apply, id_eq, indicator_of_mem h0, iteratedDeriv_one,
    conformalRadius] using hm.norm

theorem conformalRadius_pos {U : Window} {z : ℂ} (h : Disky U z) :
    0 < conformalRadius U z := by
  have hf := (rmap_norm h).1
  exact norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn
    isOpen_ball hf.1 hf.2.injOn (mem_ball_self one_pos))

theorem conformalRadius_le_omitted {U : Window} {z w : ℂ}
    (h : Disky U z) (hw : w ∉ points (cpt U z)) :
    conformalRadius U z ≤ 4 * dist z w := by
  have hf := (rmap_norm h).1
  have hb := Lib.N39_2Fin.crad_le hf.1 hf.2.injOn
    (b := 0) (by simp) (v := w) (by rwa [hf.2.image_eq])
  simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
    (rmap_norm h).2.1, dist_eq_norm, conformalRadius] using hb

theorem ball_conformalRadius_quarter {U : Window} {z : ℂ} (h : Disky U z) :
    ball z (conformalRadius U z / 4) ⊆ points (cpt U z) := by
  intro w hw
  by_contra hn
  have hle := conformalRadius_le_omitted h hn
  have hlt := mem_ball.1 hw
  rw [dist_comm] at hlt
  linarith

theorem closedBall_conformalRadius_eighth {U : Window} {z : ℂ} (h : Disky U z) :
    closedBall z (conformalRadius U z / 8) ⊆ points (cpt U z) :=
  (closedBall_subset_ball (by linarith [conformalRadius_pos h])).trans
    (ball_conformalRadius_quarter h)

theorem radius_le_conformalRadius {U : Window} {z : ℂ} (h : Disky U z)
    {r : ℝ} (hr : 0 < r) (hb : ball z r ⊆ points (cpt U z)) :
    r ≤ conformalRadius U z := by
  have hf := (rmap_norm h).1
  have hb' : ball (rmap U z 0) r ⊆ rmap U z '' ball 0 1 := by
    rwa [(rmap_norm h).2.1, hf.2.image_eq]
  simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one,
    conformalRadius] using
    Lib.N39_2Fin.le_crad hf.1 hf.2.injOn (w := 0) (by simp) hr hb'

theorem exists_omitted_of_conformalRadius_lt {U : Window} {z : ℂ}
    (h : Disky U z) {r : ℝ} (hr : conformalRadius U z < r) :
    ∃ w ∈ ball z r, w ∉ points (cpt U z) := by
  by_contra hn
  push Not at hn
  exact not_le_of_gt hr
    (radius_le_conformalRadius h ((conformalRadius_pos h).trans hr) hn)

#print axioms measurable_conformalRadius
#print axioms closedBall_conformalRadius_eighth
#print axioms exists_omitted_of_conformalRadius_lt

end CriticalFK.P38
