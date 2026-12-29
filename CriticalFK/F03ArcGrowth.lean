import CriticalFK.F03SectorArc
import CriticalFK.F03EllipticODESecond

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- A short-interval differential inequality, proved by taking the maximum norm. -/
lemma unit_interval_linear_growth {f f' : ℝ → ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hd : ∀ u ∈ Icc 0 1, HasDerivAt f (f' u) u)
    (hbound : ∀ u ∈ Icc 0 1, ‖f' u‖ ≤ a * ‖f u‖ + b) :
    ‖f 1 - f 0‖ ≤ 2 * a * ‖f 0‖ + 2 * b := by
  have hc : ContinuousOn f (Icc 0 1) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num, by norm_num⟩) hc.norm
  let M := ‖f v‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hB : 0 ≤ a * M + b := by positivity
  have hnorm (u : ℝ) (hu : u ∈ Icc 0 1) : ‖f' u‖ ≤ a * M + b :=
    (hbound u hu).trans (by gcongr; exact hmax hu)
  have hdis (u : ℝ) (hu : u ∈ Icc 0 1) : ‖f u - f 0‖ ≤ a * M + b := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hd u hu).hasDerivWithinAt)
      (fun u hu => hnorm u (Ico_subset_Icc_self hu)) u hu
    simp only [sub_zero] at h
    exact h.trans (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hu.2)])
  have hM : M ≤ 2 * ‖f 0‖ + 2 * b := by
    have htri : M ≤ ‖f v - f 0‖ + ‖f 0‖ := by
      dsimp [M]
      calc
        _ = ‖(f v - f 0) + f 0‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h := hdis v hv
    nlinarith [mul_le_mul_of_nonneg_right ha' hM0]
  have h := hdis 1 (by constructor <;> norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hM ha, mul_le_mul_of_nonneg_right ha' hb]

lemma complexJplus_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖complexJplus z‖ ≤ 1 := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := π / 2) (f := fun θ => Complex.sqrt (ellipticRadicand z θ))
    (C := 1) (fun θ _ => by
      rw [norm_complexSqrt]
      exact sqrt_le_one.mpr (ellipticRadicand_norm_le_one hz θ))
  rw [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π / 2), one_mul] at hb
  unfold complexJplus
  rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  calc
    _ ≤ (2 / π) * (π / 2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 1 := by field_simp

lemma complexJminus_deriv_norm_linear {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hr : ‖z‖ ≤ 1 / 2) :
    ‖z‖ * ‖deriv complexJminus z‖ ≤ ‖z‖ * ‖complexJminus z‖ + 1 := by
  have hl : 1 / 2 ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  have he := congrArg norm (complexJminus_ode hz)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at he
  have hp := complexJplus_norm_le_one (hr.trans (by norm_num))
  have hn := norm_sub_le (z * complexJminus z) (complexJplus z)
  rw [norm_mul] at hn
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg (norm_nonneg z)
    (norm_nonneg (deriv complexJminus z)))]

/-- The circular-arc estimate has a constant independent of the sector aperture. -/
lemma complexJminus_uniform_arc_bound {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ slitSector ε) (hr : ‖z‖ ≤ 1 / (2 * π)) :
    ‖complexJminus z - complexJminus (‖z‖ : ℂ)‖ ≤
      2 * π * ‖z‖ * ‖complexJminus (‖z‖ : ℂ)‖ + 2 * π := by
  have hhalf : ‖z‖ ≤ 1 / 2 := by
    have hπ : 1 ≤ π := by linarith [pi_gt_three]
    exact hr.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith))
  have hd (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivAt (fun u => complexJminus (sectorArc z u))
        ((((z.arg : ℂ) * Complex.I) * sectorArc z u) * deriv complexJminus (sectorArc z u)) u := by
    simpa only [Function.comp_def, smul_eq_mul] using
      ((complexJminus_hasDerivAt (slitSector_subset_slitPlane hε (sectorArc_mem hε hz hu))).differentiableAt.hasDerivAt).scomp
        u (sectorArc_hasDerivAt z u)
  have hb (u : ℝ) (hu : u ∈ Icc 0 1) :
      ‖(((z.arg : ℂ) * Complex.I) * sectorArc z u) * deriv complexJminus (sectorArc z u)‖ ≤
        (π * ‖z‖) * ‖complexJminus (sectorArc z u)‖ + π := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, norm_sectorArc]
    have h := complexJminus_deriv_norm_linear
      (slitSector_subset_slitPlane hε (sectorArc_mem hε hz hu))
      (by simpa only [norm_sectorArc] using hhalf)
    rw [norm_sectorArc] at h
    calc
      _ = |z.arg| * (‖z‖ * ‖deriv complexJminus (sectorArc z u)‖) := by ring
      _ ≤ π * (‖z‖ * ‖complexJminus (sectorArc z u)‖ + 1) := by
        exact mul_le_mul (by linarith [hz.2]) h (by positivity) pi_pos.le
      _ = _ := by ring
  have hsmall : π * ‖z‖ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * π)).mp hr
    nlinarith
  have h := unit_interval_linear_growth (by positivity) hsmall pi_pos.le hd hb
  simpa only [sectorArc_zero, sectorArc_one, mul_assoc] using h

end CriticalFK.F03
