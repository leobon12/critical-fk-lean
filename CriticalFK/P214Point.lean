import CriticalFK.P202OneLayer
import CriticalFK.P202Fibre
import IGBlueprint.Lib.N29_7TerminalLimit

/-! The one-point law of a two-valued set, at EVERY point of the window: the set does not contain the point, and
the expected label is the mean. Everything is read from the characteristic identity; no conformal invariance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal
namespace CriticalFK.P214
open S10

variable {U : Window} {c a b : ℝ} {P : Measure (Fld U × Layer)}

theorem trace_null (hU : ZBAdmissible U) (hne : points U ≠ univ) (hP : TwoValuedCoupling U c a b P) {z : ℂ}
    (hz : z ∈ points U) : P {x | z ∈ x.2.trace} = 0 := by
  have hprob : IsProbabilityMeasure P := hP.1
  obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hz)
  set m : ℝ := |a| + |b| + 1 with hm
  have hm0 : 0 < m := by positivity
  have ha : |a| ≤ m := by have := abs_nonneg b; linarith
  have hb : |b| ≤ m := by have := abs_nonneg a; linarith
  obtain ⟨C, key⟩ : ∃ C : ℝ, ∀ r : ℝ, 0 < r → 4 * r < R → P.real {x | z ∈ x.2.trace} ≤
      C * Real.exp (-(Real.log (R / (4 * r)) / (128 * m ^ 2))) := ⟨_, fun r hr h4 =>
    (measureReal_mono (s₂ := {x : Fld U × Layer | (x.2.trace ∩ ball z (r / 2)).Nonempty})
      fun x (hx : z ∈ x.2.trace) => ⟨z, hx, mem_ball_self (by positivity)⟩).trans
      (P202.coupling_hit_le hU hm0 ha hb hP hr h4 hB hne)⟩
  have hlim : Tendsto (fun r : ℝ => C *
      Real.exp (-(Real.log (R / (4 * r)) / (128 * m ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => R / (4 * r)) (𝓝[>] 0) atTop := by
      have h2 : Tendsto (fun r : ℝ => (R / 4) * r⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have : r ≠ 0 := (show (0 : ℝ) < r from hr).ne'
      field_simp
    have h3 := (Real.tendsto_log_atTop.comp h1).atTop_div_const (show (0 : ℝ) < 128 * m ^ 2 by positivity)
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul C
    rwa [mul_zero] at h4
  have h0 : P.real {x | z ∈ x.2.trace} ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    have : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R / 4 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, this] with r hr hr4
    exact key r hr (by linarith)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

/-- The mean against a test, for almost every sample. -/
theorem abs_pair_le {m : ℝ} {A : Layer} (hm : ∀ z, |layerMean U A z| ≤ m) (φ : Test U) :
    |∫ z, layerMean U A z * φ z| ≤ m * ∫ z, |φ z| := by
  have hφi : Integrable fun z => |φ z| := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφi.const_mul m) (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hm z) (abs_nonneg _)

theorem im_charGaussian (m v : ℝ) : (charGaussian m v).im = Real.exp (-(v / 2)) * Real.sin m := by
  unfold charGaussian
  rw [show Complex.I * (m : ℂ) - (v : ℂ) / 2 = ((-(v / 2) : ℝ) : ℂ) + (m : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem aemeas_cov (φ : Test U) :
    AEMeasurable (fun x : Fld U × Layer => greenCov (points U \ x.2.trace) φ φ) P :=
  (P202.aemeasurable_off (P.map Prod.snd) φ).comp_measurable measurable_snd

/-- The expected mean against a test. -/
theorem expect_pair (hU : ZBAdmissible U) (hP : TwoValuedCoupling U c a b P) (φ : Test U) :
    ∫ x, (∫ z, layerMean U x.2 z * φ z) ∂P = c * ∫ z, φ z := by
  have hprob : IsProbabilityMeasure P := hP.1
  set B : ℝ := (|c| + |a| + |b|) * ∫ z, |φ z| with hB
  let M : Fld U × Layer → ℝ := fun x => ∫ z, layerMean U x.2 z * φ z
  let V : Fld U × Layer → ℝ := fun x => greenCov (points U \ x.2.trace) φ φ
  set G := greenCov (points U) φ φ
  set I := ∫ z, φ z
  have hMm : Measurable M := (P202.measurable_mean φ).comp measurable_snd
  have hVm : AEMeasurable V P := aemeas_cov φ
  have hMB : ∀ᵐ x ∂P, |M x| ≤ B := by
    filter_upwards [hP.2.2.1] with x hx
    exact abs_pair_le (P202.abs_layerMean_le hx.2.2.2) φ
  have hV0 : ∀ x, 0 ≤ V x := fun x => Lib.N22_1Fin.greenCov_nonneg hU x.2.closed.isClosed φ
  -- the identity for the multiples
  have h1 : ∀ s : ℝ, ∫ x, Real.exp (-(s ^ 2 * V x / 2)) * Real.sin (s * M x) ∂P =
      Real.exp (-(s ^ 2 * G / 2)) * Real.sin (s * (c * I)) := by
    intro s
    have h := hP.2.2.2 univ MeasurableSet.univ (s • φ)
    simp only [preimage_univ, Measure.restrict_univ] at h
    have h2 : ∫ x, cis (x.1 (s • φ)) ∂P = charGaussian (c * ∫ z, (s • φ) z) (greenCov (points U) ⇑(s • φ) ⇑(s • φ)) := by
      rw [← P202.gff_char_const hU c (s • φ), ← hP.2.1]
      exact (integral_map measurable_fst.aemeasurable
        (Lib.N27_1Fin.cis_cont.comp_aestronglyMeasurable (measurable_distOn_apply _).aestronglyMeasurable)).symm
    have hc : ∀ W : Set ℂ, greenCov W ⇑(s • φ) ⇑(s • φ) = s ^ 2 * greenCov W φ φ := fun W =>
      Lib.N29_7.Limit.zeroGFFTestCov_smul_any W φ s
    have hi1 : ∀ x : Fld U × Layer, (∫ z, layerMean U x.2 z * (s • φ) z) = s * M x := fun x => by
      show _ = s * ∫ z, _
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show layerMean U x.2 z * (s * φ z) = _
      ring
    have hi2 : ∫ z, (s • φ) z = s * I := by
      show ∫ z, s * φ z = _
      rw [integral_const_mul]
    simp only [hc, hi1] at h
    rw [h2, hi2, hc] at h
    have hgi : Integrable (fun x => charGaussian (s * M x) (s ^ 2 * V x)) P := by
      have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
      refine Integrable.of_bound (hcc.measurable.comp_aemeasurable
        ((hMm.const_mul s).aemeasurable.prodMk (hVm.const_mul (s ^ 2)))).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      exact P202.norm_charGaussian_le _ (mul_nonneg (sq_nonneg s) (hV0 x))
    have h3 := congrArg Complex.im h
    have h4 := Complex.imCLM.integral_comp_comm hgi
    simp only [Complex.imCLM_apply, im_charGaussian] at h4
    rw [im_charGaussian] at h3
    exact h4.trans (h3.symm.trans (by rw [show c * (s * I) = s * (c * I) by ring]))
  -- divide by `s` and let `s` tend to zero
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hs, Eventually.of_forall fun n => (hs0 n).ne'⟩
  have hlim : ∀ v y : ℝ, Tendsto (fun n => (s n)⁻¹ * (Real.exp (-((s n) ^ 2 * v / 2)) * Real.sin (s n * y)))
      atTop (𝓝 y) := by
    intro v y
    have e1 : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 * v / 2))) (𝓝 0) (𝓝 1) := by
      have : Continuous fun t : ℝ => Real.exp (-(t ^ 2 * v / 2)) := by fun_prop
      simpa using this.tendsto 0
    have e2 : HasDerivAt (fun t : ℝ => Real.sin (t * y)) y 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const y).sin
      simpa using this
    have e3 := (hasDerivAt_iff_tendsto_slope_zero.1 e2).comp hs'
    have e4 := (e1.comp hs).mul e3
    rw [one_mul] at e4
    refine e4.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, zero_mul, Real.sin_zero, sub_zero, smul_eq_mul]
    ring
  have hL : Tendsto (fun n => ∫ x, (s n)⁻¹ * (Real.exp (-((s n) ^ 2 * V x / 2)) * Real.sin (s n * M x)) ∂P)
      atTop (𝓝 (∫ x, M x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_) (integrable_const _) (fun n => ?_)
      (ae_of_all _ fun x => hlim (V x) (M x))
    · have h5 : AEMeasurable (fun x => Real.exp (-((s n) ^ 2 * V x / 2))) P :=
        Real.measurable_exp.comp_aemeasurable ((hVm.const_mul _).div_const 2).neg
      exact ((h5.mul (Real.measurable_sin.comp (hMm.const_mul (s n))).aemeasurable).const_mul _).aestronglyMeasurable
    · filter_upwards [hMB] with x hx
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hs0 n)),
        abs_of_pos (Real.exp_pos _)]
      have h6 : Real.exp (-((s n) ^ 2 * V x / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg (sq_nonneg (s n)) (hV0 x); linarith)
      have h7 : |Real.sin (s n * M x)| ≤ s n * |M x| := by
        refine Real.abs_sin_le_abs.trans ?_
        rw [abs_mul, abs_of_pos (hs0 n)]
      calc _ ≤ (s n)⁻¹ * (1 * (s n * |M x|)) := by gcongr
        _ = |M x| := by have := (hs0 n).ne'; field_simp
        _ ≤ B := hx
  have hR := hlim G (c * I)
  refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
  rw [integral_const_mul, h1]

/-- **The expected label at a point is the mean.** -/
theorem expect_point (hU : ZBAdmissible U) (hne : points U ≠ univ) (hP : TwoValuedCoupling U c a b P) {z : ℂ}
    (hz : z ∈ points U) : ∫ x, layerMean U x.2 z ∂P = c := by
  have hprob : IsProbabilityMeasure P := hP.1
  obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hz)
  let r : ℕ → ℝ := fun n => (R / 2) * (1 / ((n : ℝ) + 1))
  have hr : ∀ n, 0 < r n := fun n => by positivity
  have hrR : ∀ n, 2 * r n ≤ R := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    show 2 * ((R / 2) * (1 / ((n : ℝ) + 1))) ≤ R
    nlinarith
  have hBn : ∀ n, closedBall z (2 * r n) ⊆ (U : Set ℂ) := fun n => (closedBall_subset_closedBall (hrR n)).trans hB
  have hr0 : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / 2) |>.const_mul 2
    rwa [mul_zero, mul_zero] at h
  let φ : ℕ → Test U := fun n => P202.bump z (r n) (hr n) (hBn n) 1
  have hφ0 : ∀ n w, 0 ≤ φ n w := fun n w =>
    mul_nonneg zero_le_one (Lib.N30_2AnnulusBumps.annulusBump_nonneg z (r n) (hr n) (hBn n) w)
  have hφI : ∀ n, ∫ w, φ n w = 1 := fun n => P202.integral_bump (hr n) (hBn n) 1
  have h1 : ∀ n, ∫ x, (∫ w, layerMean U x.2 w * φ n w) ∂P = c := fun n => by
    rw [expect_pair hU hP (φ n), hφI, mul_one]
  have h2 : Tendsto (fun n => ∫ x, (∫ w, layerMean U x.2 w * φ n w) ∂P) atTop (𝓝 (∫ x, layerMean U x.2 z ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (|c| + |a| + |b|) * 1) (fun n => ?_) (integrable_const _)
      (fun n => ?_) ?_
    · exact ((P202.measurable_mean (φ n)).comp measurable_snd).aestronglyMeasurable
    · filter_upwards [hP.2.2.1] with x hx
      rw [Real.norm_eq_abs]
      refine (abs_pair_le (P202.abs_layerMean_le hx.2.2.2) (φ n)).trans (le_of_eq ?_)
      congr 1
      rw [← hφI n]
      exact integral_congr_ae (ae_of_all _ fun w => abs_of_nonneg (hφ0 n w))
    · have h0 : ∀ᵐ x ∂P, z ∉ x.2.trace := measure_eq_zero_iff_ae_notMem.1 (trace_null hU hne hP hz)
      filter_upwards [h0] with x hx
      obtain ⟨i, hi⟩ := P202.exists_cell (V := U) (A := x.2) ⟨hz, hx⟩
      obtain ⟨ρ, hρ, hBρ⟩ := Metric.mem_nhds_iff.1 ((cell U x.2 i).isOpen.mem_nhds hi)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr0.eventually (gt_mem_nhds hρ)] with n hn
      have e : ∀ w, layerMean U x.2 w * φ n w = x.2.label i * φ n w := fun w => by
        by_cases hw : φ n w = 0
        · rw [hw, mul_zero, mul_zero]
        · have h3 := P202.tsupport_bump (hr n) (hBn n) 1 (subset_tsupport _ hw)
          have h4 : w ∈ points (cell U x.2 i) := hBρ (by rw [mem_ball, dist_eq_norm]; exact h3.2.trans hn)
          rw [P202.layerMean_of_mem h4]
      simp only [e]
      rw [integral_const_mul, hφI, mul_one, P202.layerMean_of_mem hi]
  simp only [h1] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

/-- A variable with the values `c ± l` and the mean `c`. -/
theorem half_abs {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : Ω → ℝ} (hY : Measurable Y)
    {c l : ℝ} (hl : 0 < l) (hv : ∀ᵐ x ∂Q, Y x = c - l ∨ Y x = c + l) (hm : ∫ x, Y x ∂Q = c) :
    Q {x | Y x = c + l} = 1 / 2 ∧ Q {x | Y x = c - l} = 1 / 2 := by
  set A : Set Ω := {x | Y x = c + l}
  set B : Set Ω := {x | Y x = c - l}
  have hA : MeasurableSet A := hY (measurableSet_singleton _)
  have hc : B =ᵐ[Q] Aᶜ := by
    filter_upwards [hv] with x hx
    refine propext ⟨fun (h : Y x = c - l) (h' : Y x = c + l) => ?_, fun h => hx.resolve_right h⟩
    linarith
  have h1 : ∫ x, Y x ∂Q = (c - l) + 2 * l * Q.real A := by
    have e : Y =ᵐ[Q] fun x => (c - l) + A.indicator (fun _ => 2 * l) x := by
      filter_upwards [hv] with x hx
      by_cases h : x ∈ A
      · rw [indicator_of_mem h]
        exact (show Y x = c + l from h).trans (by ring)
      · rw [indicator_of_notMem h, add_zero]; exact hx.resolve_right h
    rw [integral_congr_ae e, integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_const,
      integral_indicator_const _ hA]
    simp only [probReal_univ, one_smul, smul_eq_mul]
    ring
  rw [hm] at h1
  have h2 : Q.real A = 1 / 2 := by
    have : 2 * l * (Q.real A - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have h3 : Q A = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q A), show (Q A).toReal = 1 / 2 from h2,
      ENNReal.ofReal_div_of_pos two_pos]
    simp
  refine ⟨h3, ?_⟩
  rw [measure_congr hc, prob_compl_eq_one_sub hA, h3]
  simp

theorem embed_layer (V : Window) (z : ℂ) : Measurable fun A : Layer => (((V, A), z) : (Window × Layer) × ℂ) :=
  Measurable.prodMk (f := fun A : Layer => (V, A)) (g := fun _ : Layer => z)
    (Measurable.prodMk (f := fun _ : Layer => V) (g := fun A : Layer => A) measurable_const measurable_id) measurable_const

theorem measurable_mean_at (V : Window) (z : ℂ) : Measurable fun A : Layer => layerMean V A z := by
  have h := embed_layer V z
  have h2 := P202.measurable_layerMean
  generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
  have e : (fun A : Layer => layerMean V A z) = fun A => g ((V, A), z) := by rw [← hg]
  rw [e]
  exact h2.comp h

/-- **The two labels of a half-layer at a point are equally likely.** -/
theorem half_half {l : ℝ} (hl : 0 < l) (hU : ZBAdmissible U) (hne : points U ≠ univ)
    (hP : TwoValuedCoupling U c l l P) {z : ℂ} (hz : z ∈ points U) :
    P {x | layerMean U x.2 z = c + l} = 1 / 2 ∧ P {x | layerMean U x.2 z = c - l} = 1 / 2 := by
  have hprob : IsProbabilityMeasure P := hP.1
  have hm : Measurable fun x : Fld U × Layer => layerMean U x.2 z :=
    (measurable_mean_at U z).comp measurable_snd
  have h0 : ∀ᵐ x ∂P, z ∉ x.2.trace := measure_eq_zero_iff_ae_notMem.1 (trace_null hU hne hP hz)
  refine half_abs hm hl ?_ (expect_point hU hne hP hz)
  filter_upwards [h0, hP.2.2.1] with x hx h1
  obtain ⟨i, hi⟩ := P202.exists_cell (V := U) (A := x.2) ⟨hz, hx⟩
  rw [P202.layerMean_of_mem hi]
  exact h1.2.2.2 i (P202.index_of_mem hi)

end CriticalFK.P214
