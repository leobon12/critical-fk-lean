import CriticalFK.P25TreeLim

/-! P25, existence: the mean of the harmonic functions after one splitting, at a point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE.LocalSets (zeroGFFTestCov_self_nonneg)
open scoped ENNReal ContDiff
namespace CriticalFK.P25

/-- The character of a multiple of a test. -/
theorem gc_smul {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (m : ℂ → ℝ) (Φ : HTest) (t : ℝ) :
    gc D m (t • Φ) = Complex.exp (Complex.I * t * ((∫ z in D, m z * Φ z : ℝ) : ℂ) -
      (t : ℂ) ^ 2 * ((1 / 2 * zeroGFFTestCov D Φ Φ : ℝ) : ℂ)) := by
  have h1 := InteractingSLE.Coupling.zeroGFFTestCov_sum_smul (D := ⟨D, hD⟩) hDH (ι := Unit)
    (fun _ => t) (fun _ => Φ)
  simp only [Finset.univ_unique, Finset.sum_singleton, dotProduct, Matrix.mulVec,
    Matrix.of_apply] at h1
  have h2 : ∫ z in D, m z * (t • Φ : HTest) z = t * ∫ z in D, m z * Φ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show m z * (t * Φ z) = t * (m z * Φ z)
    ring
  have h3 : zeroGFFTestCov D (t • Φ : HTest) (t • Φ : HTest) = t * (zeroGFFTestCov D Φ Φ * t) := h1
  unfold gc
  rw [h2, h3]
  congr 1
  push_cast
  ring

theorem deriv_char (m G : ℝ) : HasDerivAt
    (fun t : ℝ => Complex.exp (Complex.I * t * (m : ℂ) - (t : ℂ) ^ 2 * (G : ℂ))) (Complex.I * m) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have h1 := (((h0.const_mul Complex.I).mul_const (m : ℂ)).sub ((h0.pow 2).mul_const (G : ℂ))).cexp
  convert h1 using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  simp

/-- The exponent of the character of `t` times a Gaussian. -/
def cx (m G t : ℝ) : ℂ := Complex.exp (Complex.I * t * (m : ℂ) - (t : ℂ) ^ 2 * (G : ℂ))

theorem cx_slope (m G : ℝ) {τ : ℕ → ℝ} (hτn : Tendsto τ atTop (𝓝[≠] 0)) :
    Tendsto (fun n => ((τ n)⁻¹ : ℝ) • (cx m G (τ n) - 1)) atTop (𝓝 (Complex.I * m)) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (deriv_char m G)).comp hτn
  refine h1.congr fun n => ?_
  simp [Function.comp_def, cx]

theorem cx_bound {m G K K2 t : ℝ} (hm : |m| ≤ K) (h0 : 0 ≤ G) (h1 : G ≤ K2) (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : t * (K + K2) ≤ 1) : ‖(t⁻¹ : ℝ) • (cx m G t - 1)‖ ≤ 2 * (K + K2) := by
  set z := Complex.I * (t : ℂ) * (m : ℂ) - (t : ℂ) ^ 2 * (G : ℂ) with hz
  have hzn : ‖z‖ ≤ t * (K + K2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_eq_abs, Real.norm_of_nonneg h0, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left hm ht.le) ?_
    have h2 : t ^ 2 ≤ t := by nlinarith
    exact mul_le_mul h2 h1 h0 ht.le
  have h3 := Complex.norm_exp_sub_one_le (hzn.trans hs)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
  calc _ ≤ 2 * ‖z‖ := h3
    _ ≤ 2 * (t * (K + K2)) := by linarith
    _ = _ := by ring

/-- The mean from the characters. -/
theorem mean_of_char {C : Type} [MeasurableSpace C] {μ : Measure C} [IsProbabilityMeasure μ]
    {m G : C → ℝ} {m0 G0 K K2 : ℝ} (hK2 : 0 ≤ K2) (hK : 0 ≤ K)
    (hb : ∀ᵐ c ∂μ, |m c| ≤ K ∧ 0 ≤ G c ∧ G c ≤ K2)
    (hid : ∀ t : ℝ, Integrable (fun c => cx (m c) (G c) t) μ ∧ ∫ c, cx (m c) (G c) t ∂μ = cx m0 G0 t) :
    AEStronglyMeasurable (fun c => (m c : ℂ)) μ ∧ ∫ c, (m c : ℂ) ∂μ = m0 := by
  set τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hτ0 : ∀ n, 0 < τ n := fun n => by positivity
  have hτ1 : ∀ n, τ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hτt : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hτn : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτt, Eventually.of_forall fun n => (hτ0 n).ne'⟩
  clear_value τ
  have hFi : ∀ n, Integrable (fun c => ((τ n)⁻¹ : ℝ) • (cx (m c) (G c) (τ n) - 1)) μ := fun n => by
    have h := ((hid (τ n)).1.sub (integrable_const (1 : ℂ))).smul ((τ n)⁻¹ : ℝ)
    exact h
  have hF : ∀ᵐ c ∂μ, Tendsto (fun n => ((τ n)⁻¹ : ℝ) • (cx (m c) (G c) (τ n) - 1)) atTop
      (𝓝 (Complex.I * (m c : ℂ))) := ae_of_all _ fun c => cx_slope _ _ hτn
  have hlimm := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hFi n).aestronglyMeasurable) hF
  have hm : AEStronglyMeasurable (fun c => (m c : ℂ)) μ := by
    refine (hlimm.const_mul (-Complex.I)).congr (ae_of_all _ fun c => ?_)
    show -Complex.I * (Complex.I * (m c : ℂ)) = (m c : ℂ)
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  refine ⟨hm, ?_⟩
  have hbnd : ∀ᶠ n in atTop, ∀ᵐ c ∂μ,
      ‖((τ n)⁻¹ : ℝ) • (cx (m c) (G c) (τ n) - 1)‖ ≤ 2 * (K + K2) := by
    have h1 : ∀ᶠ n in atTop, τ n * (K + K2) ≤ 1 := by
      have := hτt.mul_const (K + K2)
      rw [zero_mul] at this
      exact (this.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn => hn.le
    filter_upwards [h1] with n hn
    filter_upwards [hb] with c hc using cx_bound hc.1 hc.2.1 hc.2.2 (hτ0 n) (hτ1 n) hn
  have h1 := tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (K + K2))
    (Eventually.of_forall fun n => (hFi n).aestronglyMeasurable) hbnd (integrable_const _) hF
  have h2 : ∀ n, ∫ c, ((τ n)⁻¹ : ℝ) • (cx (m c) (G c) (τ n) - 1) ∂μ =
      ((τ n)⁻¹ : ℝ) • (cx m0 G0 (τ n) - 1) := fun n => by
    rw [integral_smul, integral_sub (hid _).1 (integrable_const _), (hid _).2, integral_const,
      probReal_univ, one_smul]
  simp only [h2] at h1
  have h3 := tendsto_nhds_unique h1 (cx_slope m0 G0 hτn)
  rw [integral_const_mul] at h3
  exact mul_left_cancel₀ Complex.I_ne_zero h3

theorem reg_open {S : Spl} {x : ℝ × ℝ} {B : ℝ} (hS : S.Ok x B) (c : Curve) : IsOpen (S.reg c) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => (hS.gd i c).V_open

theorem reg_sub {S : Spl} {x : ℝ × ℝ} {B : ℝ} (hS : S.Ok x B) (c : Curve) : S.reg c ⊆ H :=
  iUnion_subset fun i => iUnion_subset fun _ => (hS.gd i c).V_sub

theorem M_le {S : Spl} {x : ℝ × ℝ} {B : ℝ} (hS : S.Ok x B) :
    ∀ᵐ c ∂S.law, ∀ z ∈ S.reg c, |S.M c z| ≤ B := by
  filter_upwards [hS.val] with c hc z hz
  simp only [Spl.reg, mem_iUnion] at hz
  obtain ⟨i, hi, w, hw, rfl⟩ := hz
  rw [hc i hi w hw, abs_le]
  exact two_mem hw (abs_le.1 (hS.bd i).1) (abs_le.1 (hS.bd i).2)

/-- The mean of the splitting against a test. -/
theorem mean_test {S : Spl} {x : ℝ × ℝ} {B : ℝ} (hS : S.Ok x B) (Φ : HTest) :
    AEStronglyMeasurable (fun c => ((∫ z in S.reg c, S.M c z * Φ z : ℝ) : ℂ)) S.law ∧
      ∫ c, ((∫ z in S.reg c, S.M c z * Φ z : ℝ) : ℂ) ∂S.law =
        ((∫ z in H, two x.1 x.2 z * Φ z : ℝ) : ℂ) := by
  have hpr := hS.prob
  have hΦi : Integrable (Φ : ℂ → ℝ) := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hS.bx.1
  have hG : ∀ D : Set ℂ, IsOpen D → D ⊆ H → 0 ≤ 1 / 2 * zeroGFFTestCov D Φ Φ ∧
      1 / 2 * zeroGFFTestCov D Φ Φ ≤ cH * ∫ z : ℂ, (Φ z * ‖z‖) ^ 2 := fun D hD hDH => by
    have h1 := zeroGFFTestCov_self_nonneg hD hDH Φ
    have h2 := (green_le hD hDH Φ).trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (integrable_wt Φ) (ae_of_all _ fun z => sq_nonneg _)) cH_pos.le)
    exact ⟨by positivity, by linarith⟩
  refine mean_of_char (G := fun c => 1 / 2 * zeroGFFTestCov (S.reg c) Φ Φ)
    (G0 := 1 / 2 * zeroGFFTestCov H Φ Φ) (K := ∫ z, B * |Φ z|)
    ((hG H QuantumZipper.isOpen_H subset_rfl).1.trans (hG H QuantumZipper.isOpen_H subset_rfl).2)
    (integral_nonneg fun z => by positivity) ?_ fun t => ?_
  · filter_upwards [M_le hS] with c hc
    refine ⟨?_, hG _ (reg_open hS c) (reg_sub hS c)⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hΦi.abs.const_mul B).integrableOn ?_).trans
      (setIntegral_le_integral (hΦi.abs.const_mul B) (ae_of_all _ fun z => by positivity))
    refine (ae_restrict_iff' (reg_open hS c).measurableSet).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc z hz) (abs_nonneg _)
  · have e : (fun c => cx (∫ z in S.reg c, S.M c z * Φ z) (1 / 2 * zeroGFFTestCov (S.reg c) Φ Φ) t) =
        fun c => gc (S.reg c) (S.M c) (t • Φ) :=
      funext fun c => (gc_smul (reg_open hS c) (reg_sub hS c) _ Φ t).symm
    rw [e, (hS.id (t • Φ)).2]
    exact ⟨Integrable.of_bound (hS.id _).1 1 (ae_of_all _ fun c =>
      norm_gc (reg_open hS c) (reg_sub hS c) _ _),
      gc_smul (D := H) QuantumZipper.isOpen_H subset_rfl _ Φ t⟩

/-- Small bumps at a point. -/
theorem exists_bump {w : ℂ} (hw : w ∈ H) : ∃ Φ : ℕ → HTest, (∀ n z, 0 ≤ Φ n z) ∧
    (∀ n, ∫ z, Φ n z = 1) ∧ ∀ ε > 0, ∀ᶠ n in atTop, tsupport (Φ n : ℂ → ℝ) ⊆ ball w ε := by
  have hw' : 0 < w.im := hw
  set r : ℕ → ℝ := fun n => w.im / 2 * (1 / ((n : ℝ) + 1))
  have hr : ∀ n, 0 < r n := fun n => by positivity
  have hr1 : ∀ n, r n ≤ w.im / 2 := fun n => by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set f : ∀ n, ContDiffBump w := fun n => ⟨r n / 2, r n, by linarith [hr n], by linarith [hr n]⟩
  have hts : ∀ n, tsupport ((f n).normed volume) = closedBall w (r n) := fun n =>
    (f n).tsupport_normed_eq
  have hsub : ∀ n, tsupport ((f n).normed volume) ⊆ H := fun n z hz => by
    rw [hts, mem_closedBall, dist_eq_norm] at hz
    have h1 := (Complex.abs_im_le_norm (z - w)).trans hz
    rw [Complex.sub_im, abs_le] at h1
    show 0 < z.im
    linarith [h1.1, hr1 n]
  refine ⟨fun n => ⟨(f n).normed volume, (f n).contDiff_normed, (f n).hasCompactSupport_normed,
    hsub n⟩, fun n z => (f n).nonneg_normed z, fun n => (f n).integral_normed, fun ε hε => ?_⟩
  have h1 : Tendsto r atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (w.im / 2)
    rwa [mul_zero] at this
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn
  show tsupport ((f n).normed volume) ⊆ _
  rw [hts]; exact closedBall_subset_ball hn

/-- Averages converge to the value at the point. -/
theorem bump_lim {w : ℂ} {Φ : ℕ → HTest} (h0 : ∀ n z, 0 ≤ Φ n z) (h1 : ∀ n, ∫ z, Φ n z = 1)
    (h2 : ∀ ε > 0, ∀ᶠ n in atTop, tsupport (Φ n : ℂ → ℝ) ⊆ ball w ε) {D : Set ℂ} (hD : IsOpen D)
    (hw : w ∈ D) {f : ℂ → ℝ} (hfm : Measurable f) (hf : ContinuousAt f w) :
    Tendsto (fun n => ∫ z in D, f z * Φ n z) atTop (𝓝 (f w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf (ε / 2) (by positivity)
  obtain ⟨δ', hδ', hδD⟩ := Metric.isOpen_iff.1 hD w hw
  filter_upwards [h2 (min δ δ') (lt_min hδ hδ')] with n hn
  have hΦi : Integrable (Φ n : ℂ → ℝ) :=
    (Φ n).continuous.integrable_of_hasCompactSupport (Φ n).hasCompactSupport
  have hz : ∀ z, z ∉ ball w (min δ δ') → Φ n z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hn h)
  have hfull : ∀ g : ℂ → ℝ, ∫ z in D, g z * Φ n z = ∫ z, g z * Φ n z := fun g =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzD => by
      rw [hz z fun h => hzD (hδD (ball_subset_ball (min_le_right _ _) h)), mul_zero]
  have hb : ∀ z, ‖(f z - f w) * Φ n z‖ ≤ ε / 2 * Φ n z := fun z => by
    by_cases hzb : z ∈ ball w (min δ δ')
    · rw [norm_mul, Real.norm_of_nonneg (h0 n z)]
      refine mul_le_mul_of_nonneg_right ?_ (h0 n z)
      have := hδf (lt_of_lt_of_le hzb (min_le_left _ _))
      rw [Real.dist_eq] at this
      exact this.le
    · rw [hz z hzb]; simp
  have hi1 : Integrable fun z => (f z - f w) * Φ n z :=
    Integrable.mono' (hΦi.const_mul (ε / 2))
      ((hfm.sub_const _).mul (Φ n).continuous.measurable).aestronglyMeasurable (ae_of_all _ hb)
  have e : (∫ z in D, f z * Φ n z) - f w = ∫ z, (f z - f w) * Φ n z := by
    rw [hfull]
    have e1 : (fun z => f z * Φ n z) = fun z => (f z - f w) * Φ n z + f w * Φ n z := by
      funext z; ring
    rw [e1, integral_add hi1 (hΦi.const_mul _), integral_const_mul, h1]; ring
  rw [Real.dist_eq, e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hΦi.const_mul (ε / 2)) (ae_of_all _ hb)).trans_lt ?_
  rw [integral_const_mul, h1]; linarith

end CriticalFK.P25
