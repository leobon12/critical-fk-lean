import CriticalFK.P1081Records
import CriticalFK.P1152Record
import IGBlueprint.Lib.N79_1FsdCut
import IGBlueprint.Lib.N37_4FinLawInhA
import IGBlueprint.Lib.N21_2PointTestCov

/-! P1183, 1: a bounded window and the same window without the origin.
Tests are cut off near the origin; the discarded part has small variance. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Real
namespace CriticalFK.P1183
open S10 IGBlueprint.Lib

variable {U : Window}

/-- The window without the origin. -/
def punct (U : Window) : Window := ⟨points U \ {0}, U.isOpen.sdiff isClosed_singleton⟩

theorem points_punct (U : Window) : points (punct U) = points U \ {0} := rfl

theorem punct_le (U : Window) : punct U ≤ U := fun _ h => h.1

/-- A test of the punctured window as a test of the window. -/
def up (χ : Test (punct U)) : Test U := asTest U χ

@[simp] theorem up_apply (χ : Test (punct U)) (z : ℂ) : up χ z = χ z :=
  N4_7.asTest_apply (punct_le U) χ z

theorem coe_up (χ : Test (punct U)) : (up χ : ℂ → ℝ) = χ := funext (up_apply χ)

theorem up_smul (c : ℝ) (χ : Test (punct U)) : up (c • χ) = c • up χ := by
  ext z
  change up (c • χ) z = c * up χ z
  rw [up_apply, up_apply]
  rfl

theorem restrict_apply (h : Fld U) (χ : Test (punct U)) :
    restrictField (punct U) h χ = h (up χ) :=
  N4_7.restrictField_apply (punct_le U) h χ

/-- The cutoff functions. -/
def bmp (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := (1 / 2) ^ (n + 1)
  rOut := (1 / 2) ^ n
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [pow_succ]
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith

theorem bmp_near (n : ℕ) : ∀ᶠ z in 𝓝 (0 : ℂ), bmp n z = 1 := (bmp n).eventuallyEq_one

theorem bmp_far (n : ℕ) {z : ℂ} (hz : (1 / 2 : ℝ) ^ n ≤ ‖z‖) : bmp n z = 0 :=
  (bmp n).zero_of_le_dist (by rwa [dist_zero_right])

/-- The test cut off near the origin. -/
def cut (n : ℕ) (φ : Test U) : Test (punct U) :=
  ⟨fun z => (1 - bmp n z) * φ z,
    (contDiff_const.sub (bmp n).contDiff).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, by
      intro z hz
      refine ⟨φ.tsupport_subset (tsupport_mul_subset_right hz), fun h0 => ?_⟩
      rw [mem_singleton_iff.1 h0] at hz
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
      filter_upwards [bmp_near n] with w hw
      show (1 - bmp n w) * φ w = 0
      rw [hw, sub_self, zero_mul]⟩

theorem cut_apply (n : ℕ) (φ : Test U) (z : ℂ) : cut n φ z = (1 - bmp n z) * φ z := rfl

theorem cut_supp (n : ℕ) (φ : Test U) : tsupport (cut n φ) ⊆ tsupport φ :=
  tsupport_mul_subset_right

theorem abs_cut_le (n : ℕ) (φ : Test U) (z : ℂ) : |cut n φ z| ≤ |φ z| := by
  rw [cut_apply, abs_mul]
  have h0 := (bmp n).nonneg (x := z)
  have h1 := (bmp n).le_one (x := z)
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem pow_ev {z : ℂ} (hz : z ≠ 0) : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n ≤ ‖z‖ :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
    (Iic_mem_nhds (norm_pos_iff.2 hz))

theorem cut_lim (φ : Test U) {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ n in atTop, cut n φ z = φ z := by
  filter_upwards [pow_ev hz] with n hn
  rw [cut_apply, bmp_far n hn, sub_zero, one_mul]

/-- A test which vanishes near the origin is not changed by late cutoffs. -/
theorem cut_eq (φ : Test U) (h0 : (0 : ℂ) ∉ tsupport φ) :
    ∀ᶠ n in atTop, ∀ z, cut n φ z = φ z := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl 0 h0
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually (Iio_mem_nhds hr)] with n hn z
  by_cases hz : ‖z‖ < r
  · have : φ z = 0 := image_eq_zero_of_notMem_tsupport (hb (mem_ball_zero_iff.2 hz))
    rw [cut_apply, this, mul_zero]
  · rw [cut_apply, bmp_far n ((le_of_lt hn).trans (not_lt.1 hz)), sub_zero, one_mul]

/-- The variance of a test in a bounded window is at most a multiple of its square integral. -/
theorem cov_le_sq {R : ℝ} (hR : 0 < R) (hU : points U ⊆ closedBall 0 R) (e : Test U) :
    greenCov (points U) e e ≤ 8 * π * R ^ 2 * ∫ z, e z ^ 2 := by
  have hadm : LQGMetric.ZBAdmissible U :=
    LQGMetric.zbAdmissible_of_isBounded (isBounded_closedBall.subset hU)
  have h0 : 0 ≤ ∫ z, e z ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hpi := Real.pi_pos
  refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall hadm (by positivity) fun f hf => ?_
  have hfc := hf.1.continuous
  have i1 : Integrable fun z => f z ^ 2 := (hfc.pow 2).integrable_of_hasCompactSupport (by
    have := hf.2.1.mul_left (f := f)
    simpa only [pow_two] using this)
  have i2 : Integrable fun z => e z ^ 2 := (e.continuous.pow 2).integrable_of_hasCompactSupport (by
    have := e.hasCompactSupport.mul_left (f := e)
    simpa only [pow_two] using this)
  have i3 : Integrable fun z => f z * e z :=
    (hfc.mul e.continuous).integrable_of_hasCompactSupport e.hasCompactSupport.mul_left
  have h1 : (∫ z, f z * e z) ^ 2 ≤ (∫ z, f z ^ 2) * ∫ z, e z ^ 2 := by
    have key : ∀ t : ℝ, 0 ≤ (∫ z, e z ^ 2) * (t * t) + (2 * ∫ z, f z * e z) * t + ∫ z, f z ^ 2 := fun t => by
      have : ∫ z, (f z + t * e z) ^ 2 = (∫ z, e z ^ 2) * (t * t) + (2 * ∫ z, f z * e z) * t + ∫ z, f z ^ 2 := by
        have e1 : ∀ z, (f z + t * e z) ^ 2 = (t * t) * e z ^ 2 + (2 * t) * (f z * e z) + f z ^ 2 := fun z => by ring
        simp only [e1]
        have j1 : Integrable fun z => t * t * e z ^ 2 + 2 * t * (f z * e z) := (i2.const_mul _).add (i3.const_mul _)
        rw [integral_add j1 i1, integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
        ring
      rw [← this]; exact integral_nonneg fun z => sq_nonneg _
    have := discrim_le_zero key
    unfold discrim at this
    nlinarith
  have h2 : ∫ z, f z ^ 2 ≤ 4 * R ^ 2 * ∫ z, (fderiv ℝ f z Complex.I) ^ 2 := by
    refine WeakReflect.poincare (hf.1.of_le (by simp)) hf.2.1 (b := 0) fun z hz => ?_
    have h3 : z ∈ points U := hf.2.2 hz
    rw [sub_zero]
    exact (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 (hU h3))
  have hsupp : ∀ z ∉ tsupport f, fderiv ℝ f z = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  have hdc : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by simp)
  have i4 : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := (hdc.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hf.2.1 fun z hz => by
      show ‖fderiv ℝ f z‖ ^ 2 = 0
      rw [hsupp z hz]; simp)
  have h3 : ∫ z, (fderiv ℝ f z Complex.I) ^ 2 ≤ ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) i4 (ae_of_all _ fun z => ?_)
    show (fderiv ℝ f z Complex.I) ^ 2 ≤ _
    rw [← sq_abs, ← Real.norm_eq_abs]
    refine pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ f z).le_opNorm _).trans_eq ?_) 2
    rw [Complex.norm_I, mul_one]
  have h4 : QuantumZipper.dirichletEnergyOn (U : Set ℂ) f = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 :=
    QuantumZipper.K3.energy_eq_of_tsupport_subset hf.2.2
  rw [h4]
  have h5 : 4 * R ^ 2 * ∫ z, (fderiv ℝ f z Complex.I) ^ 2 ≤ 4 * R ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc (∫ z, f z * e z) ^ 2 ≤ _ := h1
    _ ≤ (4 * R ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) * ∫ z, e z ^ 2 :=
      mul_le_mul_of_nonneg_right (h2.trans h5) h0
    _ = _ := by field_simp; ring

/-- Dominated convergence for the cut tests. -/
theorem lim_of_dom (φ : Test U) {g : ℂ → ℝ} (hg : IntegrableOn g (tsupport φ)) :
    Tendsto (fun n => ∫ z, g z * cut n φ z) atTop (𝓝 (∫ z, g z * φ z)) := by
  have e : ∀ χ : ℂ → ℝ, (∀ z, |χ z| ≤ |φ z|) → ∫ z, g z * χ z = ∫ z in tsupport φ, g z * χ z :=
    fun χ hχ => (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have h1 := hχ z
      rw [image_eq_zero_of_notMem_tsupport hz, abs_zero] at h1
      rw [abs_nonpos_iff.1 h1, mul_zero]).symm
  simp only [e _ (abs_cut_le _ φ), e φ fun _ => le_rfl]
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ * C)
    (fun n => hg.1.mul (cut n φ).continuous.aestronglyMeasurable) (hg.norm.mul_const _)
    (fun n => ae_of_all _ fun z => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((abs_cut_le n φ z).trans (hC z)) (norm_nonneg _)
  · have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by rw [ae_iff]; simp
    exact (ae_restrict_of_ae h0).mono fun z hz =>
      (tendsto_const_nhds.congr' ((cut_lim φ hz).mono fun n hn => hn.symm)).const_mul _

/-- **A point has no variance**: the part near the origin is negligible. -/
theorem cov_cut (hb : Bornology.IsBounded (points U)) (φ : Test U) :
    Tendsto (fun n => greenCov (points U) (φ - up (cut n φ) : Test U) (φ - up (cut n φ) : Test U))
      atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hU : points U ⊆ closedBall 0 (max R 1) := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hd : ∀ n z, (φ - up (cut n φ) : Test U) z = φ z - cut n φ z := fun n z => by
    show φ z - up (cut n φ) z = _
    rw [up_apply]
  have h1 : Tendsto (fun n => ∫ z, (φ - up (cut n φ) : Test U) z ^ 2) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    have i1 : Integrable fun z => (2 * |φ z|) ^ 2 := by
      refine ((continuous_const.mul φ.continuous.abs).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro φ.hasCompactSupport fun z hz => ?_)
      show (2 * |φ z|) ^ 2 = 0
      rw [image_eq_zero_of_notMem_tsupport hz]; simp
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((φ - up (cut n φ) : Test U).continuous.pow 2).aestronglyMeasurable) i1
      (fun n => ae_of_all _ fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [hd]
      linarith [abs_sub (φ z) (cut n φ z), abs_cut_le n φ z]
    · have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_lim φ hz] with n hn
      rw [hd, hn, sub_self]; simp
  rw [integral_zero] at h1
  have h2 := h1.const_mul (8 * π * max R 1 ^ 2)
  rw [mul_zero] at h2
  exact squeeze_zero (fun n => N26_1Fin.greenCov_nonneg
    (LQGMetric.zbAdmissible_of_isBounded hb) le_rfl _) (fun n => cov_le_sq hR0 hU _) h2

/-- In a smaller open set the variances of the cut tests converge. -/
theorem cov_cut_sub (hb : Bornology.IsBounded (points U)) {A : Window} (hA : A ≤ U)
    (φ : Test U) : Tendsto (fun n => greenCov (points A) (cut n φ) (cut n φ)) atTop
      (𝓝 (greenCov (points A) φ φ)) := by
  have hU : LQGMetric.ZBAdmissible U := LQGMetric.zbAdmissible_of_isBounded hb
  have h2 : Tendsto (fun k => IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A (up (cut k φ) : Test U)) atTop
      (𝓝 (IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : ∀ k, ‖IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A (up (cut k φ) : Test U) - IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A φ‖ ^ 2 ≤
        greenCov (points U) (φ - up (cut k φ) : Test U) (φ - up (cut k φ) : Test U) := fun k => by
      have e : IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A φ - IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A (up (cut k φ) : Test U) =
          IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz A (φ - up (cut k φ) : Test U) := by
        have := N26_1Fin.ambientRiesz_add hU hA (φ - up (cut k φ)) (up (cut k φ))
        rw [sub_add_cancel] at this
        rw [this, add_sub_cancel_right]
      rw [norm_sub_rev, e, ← real_inner_self_eq_norm_sq, ← N26_1Fin.greenCov_eq hU hA]
      exact N26_1Fin.greenCov_le hU hA _
    have h4 := squeeze_zero (fun _ => sq_nonneg _) h3 (cov_cut hb φ)
    have h5 := (Real.continuous_sqrt.tendsto _).comp h4
    rw [Real.sqrt_zero] at h5
    exact h5.congr fun k => Real.sqrt_sq (norm_nonneg _)
  have h6 := h2.inner h2 (𝕜 := ℝ)
  simp only [← N26_1Fin.greenCov_eq hU hA, coe_up] at h6
  exact h6

/-- The law of one test, and the convergence of the cut tests along a subsequence. -/
theorem exists_sub (hb : Bornology.IsBounded (points U)) (c : ℝ) (φ : Test U) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ h ∂gffLaw U (fun _ => c),
      Tendsto (fun k => h (up (cut (ns k) φ))) atTop (𝓝 (h φ)) := by
  have hU : LQGMetric.ZBAdmissible U := LQGMetric.zbAdmissible_of_isBounded hb
  have hG := N25_2.gff_gffLaw hU (m := fun _ => c) ((locallyIntegrable_const c).locallyIntegrableOn _)
  have := hG.1
  let d : ℕ → Test U := fun n => φ - up (cut n φ)
  let X : ℕ → Fld U → ℝ := fun n h => h (d n) - ∫ z, c * d n z
  have hX : ∀ n, Measurable (X n) := fun n =>
    (LQGMetric.measurable_distOn_apply (d n)).sub_const _
  have hl : ∀ n, (gffLaw U fun _ => c).map (X n) =
      gaussianReal 0 (greenCov (points U) (d n) (d n)).toNNReal := fun n => by
    have h1 := N26_1Fin.gff_law hG (d n)
    have h2 : (gffLaw U fun _ => c).map (X n) =
        ((gffLaw U fun _ => c).map fun h => h (d n)).map fun x => x - ∫ z, c * d n z :=
      (Measure.map_map (measurable_id.sub_const _) (LQGMetric.measurable_distOn_apply (d n))).symm
    rw [h2]
    erw [h1]
    rw [gaussianReal_map_sub_const, sub_self]
  obtain ⟨ns, hns, ha⟩ := (N21_2.centered_gaussian_tendstoInMeasure
    (fun n => (hX n).aemeasurable) (fun n => N26_1Fin.greenCov_nonneg hU le_rfl _) hl
    (cov_cut hb φ)).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  have hm : Tendsto (fun k => ∫ z, c * d (ns k) z) atTop (𝓝 0) := by
    have h1 := (lim_of_dom φ (g := fun _ => c) (integrableOn_const
      φ.hasCompactSupport.isCompact.measure_lt_top.ne)).comp hns.tendsto_atTop
    have h2 := (tendsto_const_nhds (x := ∫ z, c * φ z)).sub h1
    rw [sub_self] at h2
    refine h2.congr fun k => ?_
    rw [Function.comp_apply, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show c * φ z - c * cut (ns k) φ z = c * (φ z - up (cut (ns k) φ) z)
      rw [up_apply]; ring
    · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    · exact ((cut (ns k) φ).continuous.integrable_of_hasCompactSupport
        (cut (ns k) φ).hasCompactSupport).const_mul c
  filter_upwards [ha] with h hh
  have h1 := (tendsto_const_nhds (x := h φ)).sub (hh.add hm)
  simp only [Pi.zero_apply, add_zero, sub_zero] at h1
  refine h1.congr fun k => ?_
  show h φ - (h (φ - up (cut (ns k) φ)) - _ + _) = _
  rw [map_sub]; ring

end CriticalFK.P1183
