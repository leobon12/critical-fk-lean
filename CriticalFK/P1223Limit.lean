import CriticalFK.P1223Mollify
import CriticalFK.P1223Kernel
import IGBlueprint.Lib.N76_1ApproxIdentity

/-! P1223: a distribution on a test of the box is bounded by the mixed derivative times the lower
limit of the integrals of its values on the smoothed quadrants. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint TopologicalSpace Function
open scoped ContDiff Distributions ENNReal
namespace CriticalFK.P1223

theorem mpos (j : ℕ) : (0 : ℝ) < (j : ℝ) + 1 := by positivity

theorem mx_zero {χ : ℂ → ℝ} {q : ℂ} (h : q ∉ tsupport χ) : mx χ q = 0 := by
  by_contra h0
  have h1 : q ∈ tsupport fun z => mx χ z := subset_tsupport _ h0
  exact h (tsupport_fderiv_apply_subset ℝ (1 : ℂ) (tsupport_fderiv_apply_subset ℝ Complex.I h1))

theorem continuous_mx {χ : ℂ → ℝ} (h : ContDiff ℝ ∞ χ) : Continuous (mx χ) := by
  have h2 : ContDiff ℝ 2 χ := h.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h1 : ContDiff ℝ 1 fun w => fderiv ℝ χ w 1 :=
    (h2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem compact_mx {χ : ℂ → ℝ} (h : HasCompactSupport χ) : HasCompactSupport (mx χ) :=
  HasCompactSupport.intro h fun _ hq => mx_zero hq

theorem tsupport_box {w : ℝ} {N : ℕ} {χ : HTest}
    (hχ : ∀ z, χ z ≠ 0 → |z.re| ≤ N ∧ z.im ≤ N * w) : tsupport χ ⊆ box w N := by
  refine closure_minimal (fun z hz => ?_) (isClosed_Icc.reProdIm isClosed_Icc)
  have h0 : 0 < z.im := χ.tsupport_subset (subset_tsupport _ hz)
  exact ⟨abs_le.1 (hχ z hz).1, h0.le, (hχ z hz).2⟩

theorem bmp_box {w : ℝ} {N : ℕ} (hw1 : w ≤ 1) {q : ℂ} (hq : q ∈ box w N) : bmp N q = 1 := by
  refine (bmp N).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff]
  have h : (-(N : ℝ) ≤ q.re ∧ q.re ≤ N) ∧ (0 ≤ q.im ∧ q.im ≤ N * w) := hq
  have h1 := Complex.norm_le_abs_re_add_abs_im q
  have h2 : |q.re| ≤ N := abs_le.2 h.1
  rw [abs_of_nonneg h.2.1] at h1
  have h3 : (N : ℝ) * w ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg N) hw1
  show ‖q‖ ≤ 2 * N + 1
  linarith [h.2.2]

theorem kap_one {w m d : ℝ} {N : ℕ} (hw : 0 < w) (hm : 0 < m) (hd : 2 / d ≤ m) (hd0 : 0 < d)
    (hmw : 1 / m ≤ w) (hm1 : 1 ≤ m) {p y : ℂ} (hy : y.re ∈ Icc 0 (1 / m) ∧ y.im ∈ Icc 0 (1 / m))
    (h1 : p - y ∈ box w N) (h2 : d ≤ (p - y).im) : kap w (N + 2) m p = 1 := by
  have h : (-(N : ℝ) ≤ (p - y).re ∧ (p - y).re ≤ N) ∧ (0 ≤ (p - y).im ∧ (p - y).im ≤ N * w) := h1
  simp only [Complex.sub_re, Complex.sub_im] at h h2
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hy
  have c : 1 / m ≤ 1 := (div_le_one hm).2 hm1
  have o {x : ℝ} (hx : 1 ≤ x) := Real.smoothTransition.one_of_one_le hx
  have e1 : 1 ≤ m * p.im - 1 := by
    have : 2 ≤ m * d := (div_le_iff₀ hd0).1 hd
    have : m * d ≤ m * p.im := mul_le_mul_of_nonneg_left (by linarith) hm.le
    linarith
  have e2 : (1 : ℝ) ≤ N + 2 - p.im / w := by
    have : p.im / w ≤ N + 1 := (div_le_iff₀ hw).2 (by nlinarith [h.2.2])
    linarith
  rw [kap, o e1, o e2, o (by linarith [h.1.2]), o (by linarith [h.1.1])]
  norm_num

/-- **The bound by the smoothed quadrants.** -/
theorem limit_bound {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (N : ℕ) (k : HField) (χ : HTest)
    (hχ : ∀ z, χ z ≠ 0 → |z.re| ≤ N ∧ z.im ≤ N * w) {M : ℝ} (hM : ∀ z, |mx χ z| ≤ M) :
    ‖k χ‖ₑ ≤ ENNReal.ofReal M *
      liminf (fun j : ℕ => ∫⁻ q in box w N, ‖k (kt hw (mpos j) N q)‖ₑ) atTop := by
  have hs := tsupport_box hχ
  have hKc : IsCompact (tsupport χ) := χ.hasCompactSupport
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_cthickening_subset_open hWin.isOpen χ.tsupport_subset
  obtain ⟨d, hd0, hd⟩ := hKc.exists_forall_le' (f := Complex.im) (a := 0)
    Complex.continuous_im.continuousOn fun z hz => χ.tsupport_subset hz
  let K : Compacts ℂ := ⟨Metric.cthickening δ (tsupport χ), hKc.cthickening⟩
  have hK : (K : Set ℂ) ⊆ hWin := hδV
  have hmt : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((hmt.eventually_ge_atTop (2 / δ)).and
      ((hmt.eventually_ge_atTop (2 / d)).and (hmt.eventually_ge_atTop (1 / w))))
  let m : ℕ → ℝ := fun a => ((a + J : ℕ) : ℝ) + 1
  have hm (a : ℕ) : 0 < m a := mpos _
  have (a : ℕ) : IsProbabilityMeasure (nu (m a)) := prob_nu (hm a)
  have hsm : ContDiff ℝ ∞ χ := χ.contDiff
  -- a nonzero average comes from a near point of the support
  have hnear (a : ℕ) (p : ℂ) (h : ∫ y, χ (p - y) ∂nu (m a) ≠ 0) :
      ∃ y : ℂ, (y.re ∈ Icc 0 (1 / m a) ∧ y.im ∈ Icc 0 (1 / m a)) ∧ ‖y‖ ≤ 2 / m a ∧
        p - y ∈ tsupport χ := by
    by_contra hn
    refine h (integral_eq_zero_of_ae ?_)
    filter_upwards [ae_nu (hm a), ae_nu_norm (hm a)] with y h1 h2
    exact image_eq_zero_of_notMem_tsupport fun h3 => hn ⟨y, h1, h2, h3⟩
  have hform (a : ℕ) (p : ℂ) :
      ∫ y, χ (p - y) ∂nu (m a) = ∫ q, mx χ q * ker w N (m a) q p := by
    have e : ∫ q, mx χ q * ker w N (m a) q p =
        kap w (N + 2) (m a) p * ∫ q, mx χ q * st (m a) (p - q) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ tsupport χ
      · simp only [ker, bmp_box hw1 (hs hq)]
        ring
      · simp only [mx_zero hq, zero_mul, mul_zero]
    rw [e, integral_mx_st hsm χ.hasCompactSupport (hm a)]
    by_cases h0 : ∫ y, χ (p - y) ∂nu (m a) = 0
    · rw [h0, mul_zero]
    · obtain ⟨y, hy, -, hyS⟩ := hnear a p h0
      obtain ⟨-, j2, j3⟩ := hJ (a + J) (Nat.le_add_left _ _)
      rw [kap_one hw (hm a) j2 hd0 ((one_div_le (hm a) hw).2 j3)
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) hy (hs hyS) (hd _ hyS), one_mul]
  have hcont (a : ℕ) : ContDiff ℝ ∞ fun p => ∫ y, χ (p - y) ∂nu (m a) := by
    rw [show (fun p => ∫ y, χ (p - y) ∂nu (m a)) = fun p => ∫ q, mx χ q * ker w N (m a) q p from
      funext (hform a)]
    exact InteractingSLE.Sobolev.contDiff_integral_kernel (contDiff_ker w N (m a))
      (ker_bdd hw (hm a)) fun n => Continuous.integrable_of_hasCompactSupport
        ((by fun_prop : Continuous fun ξ : ℂ => (1 + ‖ξ‖) ^ n).mul (continuous_mx hsm))
        (compact_mx χ.hasCompactSupport).mul_left
  let ψ (a : ℕ) : 𝓓^{⊤}_{K}(ℂ, ℝ) := ContDiffMapSupportedIn.of_support_subset (hcont a) (by
    intro p hp
    obtain ⟨y, -, hy, hyS⟩ := hnear a p hp
    refine Metric.mem_cthickening_of_dist_le p (p - y) δ _ hyS ?_
    rw [dist_eq_norm, sub_sub_cancel]
    exact hy.trans ((div_le_comm₀ (hm a) hδ).2 (hJ (a + J) (Nat.le_add_left _ _)).1))
  let φ : 𝓓^{⊤}_{K}(ℂ, ℝ) := ContDiffMapSupportedIn.of_support_subset χ.contDiff
    ((subset_tsupport _).trans (Metric.self_subset_cthickening _))
  have hδ0 : Tendsto (fun a => 2 / m a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hmt.comp (tendsto_add_atTop_nat J))
  have hlim := Lib.N76_1ApproxIdentity.pairing_limit hK k (fun a => nu (m a)) hδ0
    (fun a => ae_nu_norm (hm a)) φ ψ fun a z => rfl
  have hφ : TestFunction.ofSupportedIn hK φ = χ := TestFunction.ext fun _ => rfl
  rw [hφ] at hlim
  have hb (a : ℕ) : ‖k (TestFunction.ofSupportedIn hK (ψ a))‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ q in box w N, ‖k (kt hw (mpos (a + J)) N q)‖ₑ := by
    rw [pair_ker hw (hm a) k (continuous_mx hsm) (compact_mx χ.hasCompactSupport) _
      (fun p => hform a p)]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hmeas : MeasurableSet (box w N) := (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hmeas]
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ box w N
    · rw [indicator_of_mem hq, enorm_mul]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hM q)
    · rw [mx_zero fun h => hq (hs h), zero_mul, enorm_zero]
      exact zero_le
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, ← liminf_nat_add _ J]
  rw [← ((continuous_enorm.tendsto (k χ)).comp hlim).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hb)

end CriticalFK.P1223
