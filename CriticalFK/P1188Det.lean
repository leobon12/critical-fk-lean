import CriticalFK.P1133Local
import CriticalFK.P1133Sleeve
import IGBlueprint.Lib.N36_3Change

/-! P1188, deterministic part in the disk: sleeve averages of bounded
measurable functions, limits at one boundary point from tests in a rational
arc, and the extension of a disk automorphism to the circle. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric InnerProductSpace IGBlueprint
namespace CriticalFK.P1188
open S10 P205 IGBlueprint.Lib.N36_3

/-- Tests which are uniformly near have near sleeve averages. -/
theorem sleeve_near {F : ℂ → ℝ} (hm : Measurable F) {K : ℝ} (hK : ∀ w, |F w| ≤ K)
    {ψ χ : ℝ → ℝ} (hψ : AngularTest ψ) (hχ : AngularTest χ) {p q ε : ℝ}
    (hψs : tsupport ψ ⊆ Icc p q) (hχs : tsupport χ ⊆ Icc p q)
    (h : ∀ t, |ψ t - χ t| ≤ ε) (n : ℕ) :
    |(∫ w, sleeveDensity n ψ w * F w) - ∫ w, sleeveDensity n χ w * F w| ≤
      volume.real (Icc p q) * (ε * K) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (h 0)
  have hi : ∀ {ψ : ℝ → ℝ}, AngularTest ψ →
      Integrable fun p : ℝ × ℝ => prof p.1 * ψ p.2 * F (spot n p) := fun hψ =>
    (weight_integrable hψ).mul_bdd (c := K)
      (hm.comp (spot_continuous n).measurable).aestronglyMeasurable
      (Eventually.of_forall fun p => hK _)
  rw [sleeve_polar n hψ, sleeve_polar n hχ, ← integral_sub (hi hψ) (hi hχ), ← Real.norm_eq_abs]
  let b : ℝ → ℝ := (Icc p q).indicator fun _ => ε * K
  have hb : Integrable b := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp))
  have hB : ∫ x : ℝ × ℝ, prof x.1 * b x.2 = volume.real (Icc p q) * (ε * K) := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) prof b
    rw [prof_integral, one_mul, integral_indicator measurableSet_Icc, setIntegral_const,
      smul_eq_mul] at this
    exact this
  rw [← hB]
  refine norm_integral_le_of_norm_le (prof_integrable.mul_prod hb)
    (Eventually.of_forall fun x => ?_)
  have e : prof x.1 * ψ x.2 * F (spot n x) - prof x.1 * χ x.2 * F (spot n x) =
      prof x.1 * ((ψ x.2 - χ x.2) * F (spot n x)) := by ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (prof_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (prof_nonneg _)
  by_cases hx : x.2 ∈ Icc p q
  · simp only [b, indicator_of_mem hx, abs_mul]
    exact mul_le_mul (h _) (hK _) (abs_nonneg _) hε0
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψs h),
      image_eq_zero_of_notMem_tsupport fun h => hx (hχs h)]
    simp [b, indicator_of_notMem hx]

/-- Dominated convergence for the sleeves; only almost all angles count. -/
theorem sleeve_zero {F : ℂ → ℝ} (hm : Measurable F) {K : ℝ} (hK : ∀ w, |F w| ≤ K)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    (hv : ∀ᵐ t : ℝ, t ∈ tsupport ψ →
      Tendsto (fun r : ℝ => F ((r : ℂ) * cis t)) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F w) atTop (𝓝 0) := by
  simp only [sleeve_polar _ hψ]
  rw [show (0 : ℝ) = ∫ _p : ℝ × ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun p => |prof p.1 * ψ p.2| * K)
    (fun n => ((weight_integrable hψ).mul_bdd (c := K)
      (hm.comp (spot_continuous n).measurable).aestronglyMeasurable
      (Eventually.of_forall fun p => hK _)).aestronglyMeasurable)
    ((weight_integrable hψ).abs.mul_const K)
    (fun n => Eventually.of_forall fun p => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  · have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae hv
    filter_upwards [h2] with p hp
    by_cases hs : p.1 ∈ Ioo (0:ℝ) 1
    · by_cases ht : p.2 ∈ tsupport ψ
      · have h3 := (hp ht).comp (f := fun n => 1 - sleeveWidth n * (1 + p.1)) (x := atTop) (by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
          · simpa using (width_tendsto.mul_const (1 + p.1)).const_sub 1
          · have := width_pos n
            simp only [mem_Iio]
            nlinarith [hs.1])
        have h4 := h3.const_mul (prof p.1 * ψ p.2)
        rw [mul_zero] at h4
        exact h4
      · simp [image_eq_zero_of_notMem_tsupport ht]
    · simp [prof_zero hs]

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem abs_le_of_cis {t : ℝ} (ht : |t| ≤ Real.pi) : |t| ≤ Real.pi / 2 * ‖cis t - 1‖ := by
  have h1 : ‖cis t - 1‖ = 2 * |Real.sin (t / 2)| := by
    have := Complex.norm_exp_I_mul_ofReal_sub_one t
    rw [mul_comm Complex.I] at this
    rw [cis, this, Real.norm_eq_abs, abs_mul, abs_two]
  have h2 := Real.mul_abs_le_abs_sin (x := t / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at h2
  have hπ := Real.pi_pos
  have h3 : |t| = Real.pi / 2 * (2 * (2 / Real.pi * (|t| / 2))) := by field_simp
  rw [h1]
  calc |t| = _ := h3
    _ ≤ _ := by gcongr

/-- The limit at one boundary point, from the tests in one arc around it. -/
theorem point_limit {F : ℂ → ℝ} (hm : Measurable F) {K : ℝ} (hK : ∀ w, |F w| ≤ K)
    {θ p q R : ℝ} (hp : -Real.pi < p) (hpθ : p < θ) (hθq : θ < q) (hq : q < Real.pi)
    (hR : 0 < R) (hF : HarmonicOnNhd F (ball 0 1 ∩ ball (cis θ) R))
    (ht : ∀ ψ : ℝ → ℝ, AngularTest ψ → tsupport ψ ⊆ Icc p q →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F w) atTop (𝓝 0)) :
    Tendsto F (𝓝[ball 0 1] (cis θ)) (𝓝 0) := by
  let r := min (min R 1) (min (θ - p) (q - θ))
  have hr : 0 < r := lt_min (lt_min hR one_pos) (lt_min (by linarith) (by linarith))
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrp : r ≤ θ - p := (min_le_right _ _).trans (min_le_left _ _)
  have hrq : r ≤ q - θ := (min_le_right _ _).trans (min_le_right _ _)
  let F1 : ℂ → ℝ := fun w => F (cis θ * w)
  have hrot : ∀ w : ℂ, ‖cis θ * w - cis θ‖ = ‖w - 1‖ := fun w => by
    rw [show cis θ * w - cis θ = cis θ * (w - 1) by ring, norm_cis_mul]
  have hF1 : HarmonicOnNhd F1 (ball 0 1 ∩ ball 1 r) := fun w hw =>
    Lib.N80GreenDisk.harmonicAt_comp (u := F) (T := fun w => cis θ * w)
      (hF _ ⟨by rw [mem_ball_zero_iff, norm_cis_mul]; exact mem_ball_zero_iff.1 hw.1, by
        rw [mem_ball_iff_norm, hrot]
        exact (mem_ball_iff_norm.1 hw.2).trans_le hrR⟩) (analyticAt_const.mul analyticAt_id)
  have ht1 : ∀ ψ : ℝ → ℝ, AngularTest ψ → (∀ t ∈ tsupport ψ, ‖cis t - 1‖ ≤ r / 2) →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F1 w) atTop (𝓝 0) := by
    intro ψ hψ hs
    let χ : ℝ → ℝ := fun t => ψ (t - θ)
    have hχs : tsupport χ ⊆ Icc p q := by
      refine closure_minimal (fun t h => ?_) isClosed_Icc
      have h1 : t - θ ∈ tsupport ψ := subset_tsupport _ h
      have h2 := hψ.2.2 h1
      have h3 := abs_le_of_cis (abs_le.2 ⟨h2.1.le, h2.2.le⟩)
      have h4 := hs _ h1
      have h5 : |t - θ| ≤ r := by nlinarith [Real.pi_pos, Real.pi_le_four, norm_nonneg (cis (t - θ) - 1)]
      have h6 := abs_le.1 h5
      exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
    have hχ : AngularTest χ := ⟨hψ.1.comp (contDiff_id.sub contDiff_const),
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχs,
      hχs.trans fun t h => ⟨hp.trans_le h.1, h.2.trans_lt hq⟩⟩
    refine (ht χ hχ hχs).congr fun n => ?_
    rw [sleeve_polar n hψ, sleeve_polar n hχ,
      ← integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) _ ((0 : ℝ), θ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [χ, F1, Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right, spot, cis_add]
    congr 2
    ring
  let c := 4 * K / (r / 4) ^ 2
  have hlim : Tendsto (fun y => cis (-θ) * y) (𝓝[ball 0 1] (cis θ)) (𝓝 1) := by
    have h1 : Tendsto (fun y : ℂ => cis (-θ) * y) (𝓝 (cis θ)) (𝓝 (cis (-θ) * cis θ)) :=
      (continuous_const.mul continuous_id).tendsto _
    rw [← cis_add, neg_add_cancel, show cis 0 = 1 by simp [cis]] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hbd : Tendsto (fun y => c * (1 - (cis (-θ) * y).re)) (𝓝[ball 0 1] (cis θ)) (𝓝 0) := by
    simpa using (((Complex.continuous_re.tendsto 1).comp hlim).const_sub 1).const_mul c
  refine squeeze_zero_norm' ?_ hbd
  filter_upwards [self_mem_nhdsWithin,
    hlim.eventually (ball_mem_nhds (1:ℂ) (show 0 < r / 4 by linarith))] with y hy hy'
  have h3 := P1133.local_vanish (show 0 < r / 4 by linarith) (show r / 4 < r / 2 by linarith)
    (show r / 2 < r by linarith) hr1 (hm.comp (measurable_const_mul (cis θ))) (fun w => hK _)
    hF1 ht1 (z := cis (-θ) * y)
    (by rw [mem_ball_zero_iff, norm_cis_mul]; exact mem_ball_zero_iff.1 hy) hy'
  have h4 : cis θ * (cis (-θ) * y) = y := by
    rw [← mul_assoc, ← cis_add, add_neg_cancel, show cis 0 = 1 by simp [cis], one_mul]
  change |F (cis θ * (cis (-θ) * y))| ≤ _ at h3
  rw [h4] at h3
  exact h3

/-! Automorphisms of the disk on the circle. -/

theorem diskMob_back {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMob (-a) (diskMob a z) = z := by
  have h1 := diskMob_den ha hz
  have h2 := diskMob_den ha ha.le
  unfold diskMob
  have h3 : (z - a) / (1 - (starRingEnd ℂ) a * z) - -a =
      z * (1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) := by
    rw [sub_neg_eq_add, div_add' _ _ _ h1]; congr 1; ring
  have h4 : 1 - (starRingEnd ℂ) (-a) * ((z - a) / (1 - (starRingEnd ℂ) a * z)) =
      (1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) := by
    rw [map_neg, neg_mul, sub_neg_eq_add, mul_div_assoc', add_div' _ _ _ h1, one_mul]
    congr 1; ring
  rw [h3, h4, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h2]

theorem diskMob_norm_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖diskMob a z‖ = 1 := by
  have h1 := diskMob_den ha hz.le
  rw [diskMob, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1)]
  have h2 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have h3 : Complex.normSq (z - a) = Complex.normSq (1 - (starRingEnd ℂ) a * z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h2 ⊢
    linear_combination (1 - a.re * a.re - a.im * a.im) * h2
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h3
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

theorem diskMob_cont {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ContinuousAt (diskMob a) z := by
  unfold diskMob
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (diskMob_den ha hz)

/-- An automorphism of the disk extends, with its inverse, to the closed disk. -/
theorem auto_extend {N : ℂ → ℂ} (hN : DifferentiableOn ℂ N (ball 0 1))
    (hb : BijOn N (ball 0 1) (ball 0 1)) :
    ∃ A B : ℂ → ℂ, (∀ z, ‖z‖ ≤ 1 → ContinuousAt A z) ∧ (∀ z, ‖z‖ ≤ 1 → ContinuousAt B z) ∧
      EqOn N A (ball 0 1) ∧ (∀ z ∈ ball (0:ℂ) 1, B z ∈ ball (0:ℂ) 1 ∧ N (B z) = z) ∧
      ∀ z, ‖z‖ = 1 → ‖A z‖ = 1 ∧ B (A z) = z := by
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (mem_ball_self one_pos)
  obtain ⟨l, hl, he⟩ := disk_automorphism hN hb ha ha0
  have ha1 := mem_ball_zero_iff.1 ha
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; exact one_ne_zero)
  have hli : ∀ z, ‖l⁻¹ * z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_inv, hl, inv_one, one_mul]
  refine ⟨fun z => l * diskMob a z, fun z => diskMob (-a) (l⁻¹ * z),
    fun z hz => continuousAt_const.mul (diskMob_cont ha1 hz), fun z hz => ?_, he,
    fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · exact ContinuousAt.comp (g := diskMob (-a)) (f := fun z => l⁻¹ * z)
      (diskMob_cont hna (by rwa [hli])) (by fun_prop)
  · have h1 : ‖l⁻¹ * z‖ < 1 := by rw [hli]; exact mem_ball_zero_iff.1 hz
    have h2 : diskMob (-a) (l⁻¹ * z) ∈ ball (0:ℂ) 1 :=
      mem_ball_zero_iff.2 (diskMob_norm_lt hna h1)
    refine ⟨h2, ?_⟩
    rw [he _ h2, diskMob_inv ha1 h1, mul_inv_cancel_left₀ hl0]
  · rw [norm_mul, hl, one_mul, diskMob_norm_one ha1 hz]
  · simp only [inv_mul_cancel_left₀ hl0]
    exact diskMob_back ha1 hz.le

end CriticalFK.P1188
