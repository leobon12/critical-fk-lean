import CriticalFK.P604Series
import CriticalFK.P603Free

/-! P604, the harmonic part of the lateral field of the disk: a random harmonic function with covariance `-log|1 - z w̄|`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P604
open MoT MoT.S03F1 MoT.S03F3 CriticalFK.S49 CriticalFK.P603

abbrev Ix := ℕ × Bool
abbrev Coef := Ix → ℝ
/-- The law of the coefficients. -/
abbrev coefLaw : Measure Coef := gaussSeq Ix

/-- Orthonormal harmonic functions. -/
def har (i : Ix) (u : ℂ) : ℝ := (if i.2 then (u ^ (i.1 + 1)).im else (u ^ (i.1 + 1)).re) / √(i.1 + 1)
def bnd (r : ℝ) (i : Ix) : ℝ := r ^ (i.1 + 1)
def rad (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem rad_mem (n : ℕ) : rad n ∈ Ioo (0 : ℝ) 1 := by
  have h : (0 : ℝ) < n + 2 := by positivity
  have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  exact ⟨by unfold rad; linarith, by unfold rad; linarith⟩

theorem exists_rad {R : ℝ} (hR : R < 1) : ∃ n, R ≤ rad n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - R))
  refine ⟨n, ?_⟩
  have h0 : 0 < 1 - R := by linarith
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 - R := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ h0] at hn
    nlinarith
  unfold rad; linarith

theorem sum_bnd {r : ℝ} (h : r ∈ Ioo (0 : ℝ) 1) : Summable (bnd r) := by
  have h1 : Summable fun k : ℕ => r ^ (k + 1) := (summable_geometric_of_lt_one h.1.le h.2).mul_left r |>.congr fun k => by rw [pow_succ']
  refine (summable_prod_of_nonneg fun i => pow_nonneg h.1.le _).2 ⟨fun k => (hasSum_fintype _).summable, ?_⟩
  refine (h1.mul_left 2).congr fun k => ?_
  rw [tsum_fintype]; simp only [Fintype.sum_bool]; exact two_mul _

theorem bnd_nonneg {r : ℝ} (h : 0 ≤ r) (i : Ix) : 0 ≤ bnd r i := pow_nonneg h _

theorem har_le {r : ℝ} {u : ℂ} (h : ‖u‖ ≤ r) (i : Ix) : |har i u| ≤ bnd r i := by
  have h1 : (1 : ℝ) ≤ √(i.1 + 1) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)])
  have h2 : ‖u ^ (i.1 + 1)‖ ≤ r ^ (i.1 + 1) := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h _
  unfold har bnd
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le h1), div_le_iff₀ (zero_lt_one.trans_le h1)]
  have h3 : |if i.2 then (u ^ (i.1 + 1)).im else (u ^ (i.1 + 1)).re| ≤ ‖u ^ (i.1 + 1)‖ := by
    split_ifs
    · exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  have h4 : 0 ≤ r ^ (i.1 + 1) := (norm_nonneg _).trans h2
  nlinarith

theorem cont_har (i : Ix) : Continuous (har i) := by
  unfold har
  refine Continuous.div_const ?_ _
  split_ifs <;> fun_prop

def Good (ξ : Coef) : Prop := ∀ n, absSum (bnd (rad n)) ξ ≠ ⊤

theorem measurableSet_good : MeasurableSet {ξ | Good ξ} := by
  have : {ξ | Good ξ} = ⋂ n, {ξ | absSum (bnd (rad n)) ξ ≠ ⊤} := by ext; simp [Good]
  rw [this]
  exact MeasurableSet.iInter fun n => (measurableSet_eq_fun (measurable_absSum _) measurable_const).compl

theorem ae_good : ∀ᵐ ξ ∂coefLaw, Good ξ :=
  ae_all_iff.2 fun n => absSum_ne_top (bnd_nonneg (rad_mem n).1.le) (sum_bnd (rad_mem n))

/-- The random harmonic function. -/
def harm (ξ : Coef) (u : ℂ) : ℝ := by
  classical exact if Good ξ ∧ ‖u‖ < 1 then ∑' i, ξ i * har i u else 0

theorem measurable_harm : Measurable fun p : Coef × ℂ => harm p.1 p.2 := by
  classical
  have h1 : Measurable fun p : Coef × ℂ => ∑' i, p.1 i * har i p.2 :=
    Measurable.tsum fun i => ((measurable_pi_apply i).comp measurable_fst).mul ((cont_har i).measurable.comp measurable_snd)
  have h2 : MeasurableSet {p : Coef × ℂ | Good p.1 ∧ ‖p.2‖ < 1} :=
    (measurable_fst measurableSet_good).inter (measurableSet_lt measurable_snd.norm measurable_const)
  unfold harm
  exact Measurable.ite h2 h1 measurable_const

theorem summable_abs {ξ : Coef} (h : Good ξ) (n : ℕ) : Summable fun i => |ξ i| * bnd (rad n) i := by
  refine (ENNReal.summable_toReal (h n)).congr fun i => ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (bnd_nonneg (rad_mem n).1.le i))

theorem absSum_toReal {ξ : Coef} (h : Good ξ) (n : ℕ) : (absSum (bnd (rad n)) ξ).toReal = ∑' i, |ξ i| * bnd (rad n) i := by
  have h0 : ∀ i, 0 ≤ |ξ i| * bnd (rad n) i := fun i => mul_nonneg (abs_nonneg _) (bnd_nonneg (rad_mem n).1.le i)
  rw [absSum, ← ENNReal.ofReal_tsum_of_nonneg h0 (summable_abs h n), ENNReal.toReal_ofReal (tsum_nonneg h0)]

theorem term_le (ξ : Coef) {n : ℕ} {u : ℂ} (hu : ‖u‖ ≤ rad n) (i : Ix) : ‖ξ i * har i u‖ ≤ |ξ i| * bnd (rad n) i := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (har_le hu i) (abs_nonneg _)

theorem harm_le (ξ : Coef) {n : ℕ} {u : ℂ} (hu : ‖u‖ ≤ rad n) : |harm ξ u| ≤ (absSum (bnd (rad n)) ξ).toReal := by
  unfold harm
  split_ifs with h
  · rw [absSum_toReal h.1]
    exact tsum_of_norm_bounded (summable_abs h.1 n).hasSum (term_le ξ hu)
  · rw [abs_zero]; exact ENNReal.toReal_nonneg

theorem cont_harm (ξ : Coef) : ContinuousOn (harm ξ) (Metric.ball 0 1) := by
  by_cases h : Good ξ
  · intro u hu
    have hu : ‖u‖ < 1 := by simpa using hu
    obtain ⟨n, hn⟩ := exists_rad (R := (‖u‖ + 1) / 2) (by linarith)
    have h1 : ContinuousOn (fun u => ∑' i, ξ i * har i u) (Metric.closedBall 0 (rad n)) :=
      continuousOn_tsum (fun i => ((cont_har i).const_mul _).continuousOn) (summable_abs h n) fun i x hx => term_le ξ (by simpa using hx) i
    have h2 : Metric.closedBall (0 : ℂ) (rad n) ∈ 𝓝 u :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball (0 : ℂ) (rad n) by simp only [mem_ball_zero_iff]; linarith)) Metric.ball_subset_closedBall
    refine ((h1.continuousAt h2).congr ?_).continuousWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball (0 : ℂ) 1 by simpa using hu)] with v hv
    unfold harm
    rw [ite_eq_left ⟨h, by simpa using hv⟩]
  · refine continuousOn_const (c := (0 : ℝ)) |>.congr fun u _ => ?_
    unfold harm; rw [ite_eq_right fun H => h H.1]

theorem har_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : HasSum (fun i => har i z * har i w) (mixK z w) := by
  have hzw : ‖z * star w‖ < 1 := by
    rw [norm_mul, norm_star]; nlinarith [norm_nonneg z, norm_nonneg w]
  have h1 := Complex.hasSum_taylorSeries_neg_log hzw
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  have h3 := Complex.hasSum_re h2
  have e0 : (-Complex.log (1 - z * star w) - ∑ i ∈ Finset.range 1, (z * star w) ^ i / (i : ℂ)).re = mixK z w := by
    simp [mixK, Complex.log_re]
  rw [e0] at h3
  obtain ⟨n, hn⟩ := exists_rad (R := max ‖z‖ ‖w‖) (max_lt hz hw)
  have hs : Summable fun i => har i z * har i w := by
    refine Summable.of_norm_bounded (sum_bnd (rad_mem n)) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have a := har_le ((le_max_left _ _).trans hn) (u := z) i
    have b := har_le ((le_max_right _ _).trans hn) (u := w) i
    have c : bnd (rad n) i ≤ 1 := pow_le_one₀ (rad_mem n).1.le (rad_mem n).2.le
    nlinarith [abs_nonneg (har i z), abs_nonneg (har i w)]
  have h4 : ∀ k : ℕ, HasSum (fun b : Bool => har (k, b) z * har (k, b) w) (((z * star w) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re) := fun k => by
    have e : ∑ b : Bool, har (k, b) z * har (k, b) w = ((z * star w) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re := by
      have hk : (0 : ℝ) < k + 1 := by positivity
      have hq : √((k : ℝ) + 1) * √((k : ℝ) + 1) = k + 1 := Real.mul_self_sqrt hk.le
      have e1 : ((z * star w) ^ (k + 1)).re = (z ^ (k + 1)).re * (w ^ (k + 1)).re + (z ^ (k + 1)).im * (w ^ (k + 1)).im := by
        rw [mul_pow, ← star_pow, Complex.mul_re]
        show _ - _ * -(w ^ (k + 1)).im = _
        rw [show (star (w ^ (k + 1))).re = (w ^ (k + 1)).re from rfl]; ring
      have e2 : ((z * star w) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re = ((z * star w) ^ (k + 1)).re / (k + 1) := by
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; push_cast; rfl
      rw [e2, e1, Fintype.sum_bool]
      simp only [har, ite_true, Bool.false_eq_true, ite_false]
      rw [div_mul_div_comm, div_mul_div_comm, hq]
      ring
    rw [← e]; exact hasSum_fintype _
  have h5 := hs.hasSum.prod_fiberwise h4
  have h6 := h3.unique h5
  rw [h6]
  exact hs.hasSum

theorem test_rad (φ : Test pWin) : ∃ n, ∀ z, rad n < ‖z‖ → φ z = 0 := by
  have hc : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  rcases (tsupport φ).eq_empty_or_nonempty with h | h
  · exact ⟨0, fun z _ => image_eq_zero_of_notMem_tsupport (by rw [h]; exact notMem_empty z)⟩
  · obtain ⟨z₀, hz₀, hm⟩ := hc.exists_isMaxOn h continuous_norm.continuousOn
    obtain ⟨n, hn⟩ := exists_rad (mem_p.1 (φ.tsupport_subset hz₀)).2
    exact ⟨n, fun z hz => image_eq_zero_of_notMem_tsupport fun h' => absurd (hm h') (not_le.2 (hn.trans_lt hz))⟩

theorem int_test (φ : Test pWin) : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

/-- The harmonic part as a field. -/
def harmF (ξ : Coef) : PField := regular pWin (harm ξ)

theorem p_sub_ball : points pWin ⊆ Metric.ball 0 1 := fun u hu => by simpa using (mem_p.1 hu).2

theorem cont_harm_p (ξ : Coef) : ContinuousOn (harm ξ) (points pWin) := (cont_harm ξ).mono p_sub_ball

theorem measurable_harmF : Measurable harmF :=
  S03S2.meas_reg measurable_harm fun ξ => S03S2.loc_cont (cont_harm_p ξ)

theorem harmF_apply (ξ : Coef) (φ : Test pWin) : harmF ξ φ = ∫ z, harm ξ z * φ z :=
  S03S2.reg_apply (S03S2.loc_cont (cont_harm_p ξ)) φ

theorem gauss_harm : IsGauss pWin mixK coefLaw harmF := by
  refine ⟨inferInstance, measurable_harmF.aemeasurable, fun φ => ?_⟩
  obtain ⟨n, hn⟩ := test_rad φ
  have hr := rad_mem n
  set r := rad n
  have hφ := int_test φ
  let c : Ix → ℝ := fun i => ∫ z, har i z * φ z
  have hle : ∀ i z, ‖har i z * φ z‖ ≤ bnd r i * ‖φ z‖ := fun i z => by
    rw [norm_mul]
    by_cases hz : ‖z‖ ≤ r
    · exact mul_le_mul_of_nonneg_right (har_le hz i) (norm_nonneg _)
    · rw [hn z (not_le.1 hz), norm_zero, mul_zero, mul_zero]
  have hi : ∀ i, Integrable fun z => har i z * φ z := fun i =>
    (hφ.norm.const_mul (bnd r i)).mono' ((cont_har i).mul φ.continuous).aestronglyMeasurable (ae_of_all _ (hle i))
  have hn1 : ∀ i, ∫ z, ‖har i z * φ z‖ ≤ bnd r i * ∫ z, ‖φ z‖ := fun i => by
    rw [← integral_const_mul]
    exact integral_mono (hi i).norm (hφ.norm.const_mul _) (hle i)
  have hc : Summable fun i => |c i| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => (norm_integral_le_integral_norm _).trans (hn1 i)) ((sum_bnd hr).mul_right _)
  -- the pairing is a series
  have e1 : ∀ᵐ ξ ∂coefLaw, harmF ξ φ = ∑' i, ξ i * c i := by
    filter_upwards [ae_good] with ξ hξ
    have h1 := hasSum_integral_of_summable_integral_norm (F := fun i z => ξ i * (har i z * φ z)) (μ := (volume : Measure ℂ))
      (fun i => (hi i).const_mul _) (by
        refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
          ((summable_abs hξ n).mul_right (∫ z, ‖φ z‖))
        simp only [norm_mul (ξ i)]
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hn1 i) (norm_nonneg _))
    simp only [integral_const_mul] at h1
    rw [h1.tsum_eq, harmF_apply]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    by_cases hz : ‖z‖ ≤ r
    · unfold harm
      rw [ite_eq_left ⟨hξ, hz.trans_lt hr.2⟩, ← tsum_mul_right]
      exact tsum_congr fun i => mul_assoc _ _ _
    · rw [hn z (not_le.1 hz), mul_zero]; simp
  have e2 : HasSum (fun i => c i ^ 2) (pair mixK φ φ) := by
    have h1 := hasSum_integral_of_summable_integral_norm (μ := (volume : Measure ℂ).prod (volume : Measure ℂ))
      (F := fun i (p : ℂ × ℂ) => (har i p.1 * φ p.1) * (har i p.2 * φ p.2)) (fun i => (hi i).mul_prod (hi i)) (by
        refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
          ((sum_bnd hr).mul_right ((∫ z, ‖φ z‖) * ∫ z, ‖φ z‖))
        simp only [norm_mul (har i _ * φ _)]
        rw [integral_prod_mul (fun z => ‖har i z * φ z‖) fun z => ‖har i z * φ z‖]
        have a := hn1 i
        have b : bnd r i ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have b0 := bnd_nonneg hr.1.le i
        have d : 0 ≤ ∫ z, ‖φ z‖ := integral_nonneg fun _ => norm_nonneg _
        have d1 : 0 ≤ ∫ z, ‖har i z * φ z‖ := integral_nonneg fun _ => norm_nonneg _
        calc _ ≤ (bnd r i * ∫ z, ‖φ z‖) * (bnd r i * ∫ z, ‖φ z‖) := mul_le_mul a a d1 (by positivity)
          _ = (bnd r i * bnd r i) * ((∫ z, ‖φ z‖) * ∫ z, ‖φ z‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    have a1 : ∀ i, ∫ p : ℂ × ℂ, (har i p.1 * φ p.1) * (har i p.2 * φ p.2) ∂(volume : Measure ℂ).prod volume = c i ^ 2 := fun i => by
      rw [integral_prod_mul (fun z => har i z * φ z) fun z => har i z * φ z, sq]
    simp only [a1] at h1
    have h7 : pair mixK φ φ = ∫ p : ℂ × ℂ, ∑' i, har i p.1 * φ p.1 * (har i p.2 * φ p.2) ∂(volume : Measure ℂ).prod volume := ?_
    · rw [h7]; exact h1
    rw [pair_prod ker_mix]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    by_cases h1 : p.1 ∈ points pWin
    · by_cases h2 : p.2 ∈ points pWin
      · have := (har_mul (mem_p.1 h1).2 (mem_p.1 h2).2).mul_right (φ p.1 * φ p.2)
        rw [mul_assoc, ← this.tsum_eq]
        exact tsum_congr fun i => by ring
      · rw [test_off φ h2]; simp
    · rw [test_off φ h1]; simp
  rw [integral_congr_ae (e1.mono fun ξ h => by rw [h]), charGaussian_zero, ← e2.tsum_eq]
  have h := series_char hc
  exact h.trans (by congr 1)

/-! ## The lateral field of the disk is the one of the plane plus the harmonic part -/

abbrev LatSample := PlaneField × Coef
def latSampleLaw : Measure LatSample := (gaussField ⊤ latC).prod coefLaw
instance : IsProbabilityMeasure latSampleLaw := by unfold latSampleLaw; infer_instance

def latG (p : LatSample) : PField := restrictField pWin p.1 + harmF p.2

theorem measurable_latG : Measurable latG :=
  S03S2.meas_add ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst) (measurable_harmF.comp measurable_snd)

theorem gauss_latC : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
  have : ∃ P, IsGaussField ⊤ latC P := latC_exists
  unfold gaussField; rw [dite_eq_left this]; exact this.choose_spec

theorem latG_law : latSampleLaw.map latG = halfLat := by
  have H : IsGauss pWin latD latSampleLaw latG := by
    refine ⟨inferInstance, measurable_latG.aemeasurable, fun φ => ?_⟩
    have e : ∀ p : LatSample, cis (latG p φ) = cis (p.1 (asTest ⊤ φ)) * cis (harmF p.2 φ) := fun p => by
      rw [← cis_add, ← restrict_eval (V := pWin) le_top p.1 φ]; rfl
    simp only [e]
    unfold latSampleLaw
    rw [integral_prod_mul (fun h : PlaneField => cis (h (asTest ⊤ φ))) fun ξ => cis (harmF ξ φ), gauss_harm.char φ, gauss_latC.2,
      charGaussian_mul]
    congr 1
    have h1 := Ker.mono (V := pWin) le_top (MoT.S03J1.ker_latC (⊤ : Window))
    have h2 : (∫ z, ∫ w, latC z w * asTest ⊤ φ z * asTest ⊤ φ w) = pair latC φ φ := by
      unfold pair; simp only [asTest_apply (le_top : pWin ≤ ⊤) φ]
    rw [h2]
    refine (pair_add_ker h1 ker_mix (Eventually.of_forall fun p _ _ => ?_) φ φ).symm
    unfold latD latC mixK; ring
  exact H.map_eq

end CriticalFK.P604
