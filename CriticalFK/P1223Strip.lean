import IGBlueprint.Lib.N37_3Obs

/-! P1223, part 1: a test with values in `[0,1]` in a thin box at the edge of the half-plane has
dual norm at most `C w ^ (3/2)` for the zero-boundary free field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open LQGMetric QuantumZipper QuantumZipper.K3 IGBlueprint.Lib.N37_3St
namespace CriticalFK.P1223

/-- The indicator of the box `|re| ≤ R, 0 ≤ im ≤ a`. -/
def bI (R a : ℝ) (z : ℂ) : ℝ :=
  (Icc (-R) R).indicator (fun _ => (1 : ℝ)) z.re * (Icc 0 a).indicator (fun _ => 1) z.im

theorem bI_nonneg (R a : ℝ) (z : ℂ) : 0 ≤ bI R a z :=
  mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem bI_of_mem {R a : ℝ} {z : ℂ} (h1 : z.re ∈ Icc (-R) R) (h2 : z.im ∈ Icc 0 a) :
    bI R a z = 1 := by simp [bI, h1, h2]

/-- The boundary bound on a box, for `f` vanishing on the real line. -/
theorem integral_bI_abs_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x : ℝ, f x = 0) {R a l : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hl : 0 < l) :
    Integrable (fun z => bI R a z * |f z|) ∧ ∫ z, bI R a z * |f z| ≤
      l * (a / 2 * (∫ z, (fderiv ℝ f z Complex.I) ^ 2)) + R * a ^ 2 / l := by
  set Q : ℝ → ℝ := fun x => ∫ t, vd f x t ^ 2 with hQ
  obtain ⟨hQi, hQE⟩ := integral_vd_sq hf hfc
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => integral_nonneg fun t => sq_nonneg _
  set A1 : ℝ → ℝ := (Icc (-R) R).indicator Q with hA1
  set B1 : ℝ → ℝ := (Icc 0 a).indicator fun _ => 1 with hB1
  set A2 : ℝ → ℝ := (Icc (-R) R).indicator fun _ => 1 with hA2
  have hA1i : Integrable A1 := hQi.indicator measurableSet_Icc
  have hbound : ∀ z : ℂ, bI R a z * |f z| ≤
      l / 2 * (A1 z.re * B1 z.im) + a / (2 * l) * (A2 z.re * B1 z.im) := by
    intro z
    by_cases hre : z.re ∈ Icc (-R) R
    · by_cases him : z.im ∈ Icc 0 a
      · rw [bI_of_mem hre him, one_mul, hA1, hB1, hA2, indicator_of_mem hre,
          indicator_of_mem him, indicator_of_mem hre, mul_one, mul_one, mul_one]
        have hy : 0 ≤ z.im := him.1
        have h1 := abs_le_vert hf hy (hf0 z.re) hl
        rw [← mk_eq_add, Complex.eta] at h1
        have h2 : ∫ t in (0 : ℝ)..z.im, vd f z.re t ^ 2 ≤ Q z.re := by
          rw [intervalIntegral.integral_of_le hy]
          exact setIntegral_le_integral (integrable_vd_sq hf hfc _)
            (Eventually.of_forall fun t => sq_nonneg _)
        have h3 : z.im / (2 * l) ≤ a / (2 * l) := by gcongr; exact him.2
        calc |f z| ≤ l / 2 * (∫ t in (0 : ℝ)..z.im, vd f z.re t ^ 2) + z.im / (2 * l) := h1
          _ ≤ l / 2 * Q z.re + a / (2 * l) := by gcongr
      · have e1 : bI R a z = 0 := by simp [bI, him]
        rw [e1, zero_mul, hB1, indicator_of_notMem him, mul_zero, mul_zero, mul_zero, mul_zero,
          add_zero]
    · have e1 : bI R a z = 0 := by simp [bI, hre]
      rw [e1, zero_mul, hA1, hA2, indicator_of_notMem hre, indicator_of_notMem hre]
      simp
  have hRi : Integrable fun z : ℂ =>
      l / 2 * (A1 z.re * B1 z.im) + a / (2 * l) * (A2 z.re * B1 z.im) :=
    ((integrable_re_im hA1i (integrable_ind_Icc _ _)).const_mul _).add
      ((integrable_re_im (integrable_ind_Icc _ _) (integrable_ind_Icc _ _)).const_mul _)
  have hi : Integrable (fun z => bI R a z * |f z|) := by
    refine hRi.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (integrable_re_im (integrable_ind_Icc _ _)
        (integrable_ind_Icc _ _)).aestronglyMeasurable.mul hf.continuous.abs.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (bI_nonneg R a z) (abs_nonneg _))]
      exact hbound z
  refine ⟨hi, (integral_mono hi hRi hbound).trans ?_⟩
  rw [integral_add ((integrable_re_im hA1i (integrable_ind_Icc _ _)).const_mul _)
      ((integrable_re_im (integrable_ind_Icc _ _) (integrable_ind_Icc _ _)).const_mul _),
    integral_const_mul, integral_const_mul, integral_re_im, integral_re_im,
    integral_ind_Icc (by linarith), integral_ind_Icc (by linarith), ← hQE]
  have hA1le : ∫ x, A1 x ≤ ∫ x, Q x := by
    rw [hA1, integral_indicator measurableSet_Icc]
    exact setIntegral_le_integral hQi (Eventually.of_forall hQ0)
  have : l / 2 * ((∫ x, A1 x) * (a - 0)) ≤ l / 2 * ((∫ x, Q x) * (a - 0)) := by gcongr
  have e2 : a / (2 * l) * ((R - -R) * (a - 0)) = R * a ^ 2 / l := by field_simp; ring
  rw [e2]
  linarith

/-- The vertical energy is at most the energy. -/
theorem vert_energy_le {f : ℂ → ℝ} (hf : f ∈ zeroSpace (points hWin)) :
    ∫ z, (fderiv ℝ f z Complex.I) ^ 2 ≤ 2 * Real.pi * ‖gradFeat (points hWin) f‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (WithTop.coe_le_coe.2 le_top)
  have hfc : HasCompactSupport f := hf.2.1
  have hDc : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have hV := isDNSpace_zeroSpace (points hWin)
  have hE : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * Real.pi * ‖gradFeat (points hWin) f‖ ^ 2 := by
    rw [norm_gradFeat_sq (hV.smooth f hf) (hV.energy f hf), dirichletEnergyOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · field_simp
    · intro z hz
      have : z ∉ tsupport f := fun h => hz (hf.2.2 h)
      have h0 : fderiv ℝ f z = 0 := by
        by_contra h
        exact this (support_fderiv_subset ℝ h)
      rw [h0, norm_zero]
      norm_num
  rw [← hE]
  refine integral_mono ?_ ?_ fun z => ?_
  · have hs : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ fun z => fderiv ℝ f z Complex.I) :=
      (hfc.fderiv_apply (𝕜 := ℝ) Complex.I).comp_left (by norm_num)
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_pow 2).comp (hDc.clm_apply continuous_const)) hs
  · have hs : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ fun z => ‖fderiv ℝ f z‖) :=
      (hfc.fderiv (𝕜 := ℝ)).norm.comp_left (by norm_num)
    exact Continuous.integrable_of_hasCompactSupport ((continuous_pow 2).comp hDc.norm) hs
  · have := (fderiv ℝ f z).le_opNorm Complex.I
    rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at this
    have := sq_le_sq' (neg_le_of_abs_le this) (le_of_abs_le this)
    simpa using this

/-- **The dual norm of a test in a thin box.** -/
theorem norm_zbRiesz_box_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (φ : HTest)
    (h0 : ∀ z, |φ z| ≤ bI R a z) :
    ‖zbRiesz hWin φ‖ ≤ 2 * Real.sqrt (a / 2 * (2 * Real.pi) * (R * a ^ 2)) := by
  refine norm_zbRiesz_le_of_bound Lib.N37_3.hWin_adm Lib.N37_3A.hpos_H _ (by positivity)
    fun f hf => ?_
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (WithTop.coe_le_coe.2 le_top)
  have hf0 : ∀ x : ℝ, f x = 0 := fun x => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h' : (0 : ℝ) < (x : ℂ).im := hf.2.2 h
    simp at h'
  have hE := vert_energy_le hf
  set g := ‖gradFeat (points hWin) f‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  have key : ∀ l : ℝ, 0 < l → |∫ z, f z * φ z| ≤
      l * (a / 2 * (2 * Real.pi * g ^ 2)) + R * a ^ 2 / l := by
    intro l hl
    obtain ⟨hi, hb⟩ := integral_bI_abs_le hf1 hf.2.1 hf0 hR ha hl
    have h1 : |∫ z, f z * φ z| ≤ ∫ z, bI R a z * |f z| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h0 z) (abs_nonneg _)
    refine h1.trans (hb.trans ?_)
    gcongr
  have h2 := le_two_sqrt_of_forall (by positivity) (by positivity) key
  have e : a / 2 * (2 * Real.pi * g ^ 2) * (R * a ^ 2) =
      a / 2 * (2 * Real.pi) * (R * a ^ 2) * g ^ 2 := by ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hg0, ← mul_assoc] at h2
  exact h2

end CriticalFK.P1223
