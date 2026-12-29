import CriticalFK.P29SquareLog
import CriticalFK.P29RadialAreaEnergy
import CriticalFK.P29InverseControl

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- A finite constant is sufficient here; no sharp metric constant is needed. -/
def metricDistortionConstant (K : ℝ≥0) : ℝ≥0 :=
  ⟨8 * ((K : ℝ) + 1) * Real.exp (32768 * Real.pi * ((K : ℝ) + 1)), by positivity⟩

/-- The inverse energy on nested squares upgrades the quarter-radius
comparison to an equal-radius comparison. -/
theorem equal_radius_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall x (4 * r) ⊆ f.source)
    (hq : S16.outerRadius f x r ≤ (K + 1 : ℝ≥0) * S16.innerRadius f x (4 * r)) :
    S16.outerRadius f x r ≤ (metricDistortionConstant K : ℝ≥0∞) *
      S16.innerRadius f x r := by
  have hx : x ∈ f.source := hs (mem_closedBall_self (by positivity))
  have hsr : closedBall x r ⊆ f.source :=
    (closedBall_subset_closedBall (by linarith)).trans hs
  have hcircle := sphere_subset_closedBall.trans hsr
  obtain ⟨hlpos, hlfin⟩ := innerRadius_pos_lt_top f hx hr hcircle
  obtain ⟨hspos, hsfin⟩ := innerRadius_pos_lt_top f hx (by positivity)
    (sphere_subset_closedBall.trans hs)
  have hLfin := outerRadius_lt_top f hr.le hcircle
  let L := (S16.outerRadius f x r).toReal
  let l := (S16.innerRadius f x r).toReal
  let s := (S16.innerRadius f x (4 * r)).toReal
  let H : ℝ := (K : ℝ) + 1
  let C : ℝ := 32768 * Real.pi * H
  have hH : 0 < H := by dsimp [H]; positivity
  have hl : 0 < l := ENNReal.toReal_pos hlpos.ne' hlfin.ne
  have hs0 : 0 < s := ENNReal.toReal_pos hspos.ne' hsfin.ne
  obtain ⟨z, hz, hzeq⟩ := innerRadius_attained hr.le (f.continuousOn.mono hcircle)
  have hzdist : dist (f z) (f x) = l := by
    dsimp [l]
    rw [hzeq, ENNReal.toReal_ofReal dist_nonneg]
  have hlL : l ≤ L := by
    apply ENNReal.toReal_mono hLfin.ne
    rw [hzeq]
    exact le_iSup_of_le ⟨z, hz⟩ le_rfl
  have hL : 0 < L := hl.trans_le hlL
  have hLs : L ≤ H * s := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hsfin.ne) hq
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_one] using hh
  let b := L / (8 * H)
  have hb : 0 < b := div_pos hL (by positivity)
  have hLb : L = 8 * H * b := by dsimp [b]; field_simp
  have h6b : 6 * b < s := by nlinarith
  have h4b : 4 * b < s := by linarith
  have htarget : closedBall (f x) (6 * b) ⊆ f.target := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := ball_innerRadius_subset_image_ball f (by positivity) hs
      ((closedBall_subset_ball h6b) hy)
    exact f.map_source (hs (ball_subset_closedBall hw))
  have hpreimage : f.symm '' closedBall (f x) (4 * b) ⊆ closedBall x (4 * r) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := ball_innerRadius_subset_image_ball f (by positivity) hs
      ((closedBall_subset_ball h4b) hy)
    rw [f.left_inv (hs (ball_subset_closedBall hw))]
    exact ball_subset_closedBall hw
  have hcontrol := inverse_radialControl_of_quarter_bound f K h
  have hA : 1 ≤ 4 * ((K : ℝ) + 1) := by nlinarith [K.coe_nonneg]
  have hA0 : 0 < 4 * ((K : ℝ) + 1) := by positivity
  let B := closedBall (f x) (4 * b)
  have hBs : B ⊆ f.symm.source :=
    (closedBall_subset_closedBall (by linarith : 4 * b ≤ 6 * b)).trans htarget
  let F : ℂ → ℝ := B.indicator (fun y => ‖fderiv ℝ f.symm y‖ ^ 2)
  have hi := integrableOn_sq_norm_fderiv_of_radialControl f.symm hA0 (by norm_num)
    hcontrol (isCompact_closedBall _ _) hBs
  have hFi : Integrable F := hi.integrable_indicator measurableSet_closedBall
  have hF0 : ∀ y, 0 ≤ F y := fun y => indicator_nonneg (fun _ _ => sq_nonneg _) y
  have hFd : ∀ y ∈ closedBall (f x) (4 * b), ‖fderiv ℝ f.symm y‖ ^ 2 ≤ F y := by
    intro y hy
    simp only [F, B, indicator_of_mem hy, le_refl]
  have henergy : (∫ y, F y) ≤ 256 * Real.pi * H * r ^ 2 := by
    rw [show (∫ y, F y) = ∫ y in B, ‖fderiv ℝ f.symm y‖ ^ 2 from
      integral_indicator measurableSet_closedBall]
    have hh := radial_integral_energy_le_image f.symm hA0 (by norm_num) hcontrol
      (isCompact_closedBall _ _) hBs
    have hvol := ENNReal.toReal_mono
      ((isCompact_closedBall x (4 * r)).measure_ne_top (μ := (volume : Measure ℂ)))
      (measure_mono hpreimage)
    rw [Complex.volume_closedBall] at hvol
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * r),
      ENNReal.coe_toReal, NNReal.coe_real_pi] at hvol
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
    exact hh'.trans_eq (by dsimp [H]; ring)
  have hbound : L ≤ 8 * H * Real.exp C * l := by
    by_cases hab : l ≤ b
    · have hlog := radial_square_log_bound f.symm hA 4 hcontrol hl hab htarget
        hFi hF0 hFd hzdist.le
      rw [f.left_inv (hcircle hz), f.left_inv hx, mem_sphere.mp hz] at hlog
      have hlog' : Real.log (b / l) ≤ C := by
        have hh := hlog.trans (mul_le_mul_of_nonneg_left henergy (by norm_num : 0 ≤ (128 : ℝ)))
        have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
        apply (mul_le_mul_iff_right₀ hsq).mp
        dsimp [C]
        nlinarith
      have he := Real.exp_le_exp.mpr hlog'
      rw [Real.exp_log (div_pos hb hl)] at he
      have hb' := (div_le_iff₀ hl).mp he
      nlinarith
    · have hb' : b ≤ l := (lt_of_not_ge hab).le
      have he : 1 ≤ Real.exp C := Real.one_le_exp_iff.mpr (by dsimp [C, H]; positivity)
      have hh : b ≤ Real.exp C * l := hb'.trans (le_mul_of_one_le_left hl.le he)
      nlinarith
  rw [← ENNReal.ofReal_toReal hLfin.ne, ← ENNReal.ofReal_toReal hlfin.ne,
    ← ENNReal.ofReal_coe_nnreal (p := metricDistortionConstant K),
    ← ENNReal.ofReal_mul (metricDistortionConstant K).coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hbound

end CriticalFK.P29
