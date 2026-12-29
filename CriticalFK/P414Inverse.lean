import CriticalFK.S22StatementsCalibration
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! P414: U11.7g, p.212. Bracketing `u < 1/c < u'` of the calibrated constant by bounded responses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace CriticalFK.P414

theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y h
  have hm (z : ℝ) : Real.tanh z ∈ Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh z, Real.tanh_lt_one z⟩
  rw [← Real.strictMonoOn_artanh.lt_iff_lt (hm x) (hm y), Real.artanh_tanh, Real.artanh_tanh]
  exact h

theorem tanh_continuous : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

theorem abs_tanh_le (x : ℝ) : |Real.tanh x| ≤ 1 := (Real.abs_tanh_lt_one x).le

theorem integrable_tanh (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Integrable (fun y => Real.tanh (a * y)) μ :=
  Integrable.of_bound (tanh_continuous.comp
    (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun _ => abs_tanh_le _)

theorem response_mono {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ y ∂μ, 0 ≤ y) {a b : ℝ}
    (hab : a ≤ b) : S22.calibrationResponse μ a ≤ S22.calibrationResponse μ b :=
  integral_mono_ae (integrable_tanh μ a) (integrable_tanh μ b)
    (h.mono fun _ hy => tanh_strictMono.monotone (mul_le_mul_of_nonneg_right hab hy))

theorem response_strict {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ∀ᵐ y ∂μ, 0 < y) {a b : ℝ}
    (hab : a < b) : S22.calibrationResponse μ a < S22.calibrationResponse μ b := by
  have hlt : ∀ᵐ y ∂μ, Real.tanh (a * y) < Real.tanh (b * y) :=
    h.mono fun _ hy => tanh_strictMono (mul_lt_mul_of_pos_right hab hy)
  unfold S22.calibrationResponse
  rw [← sub_pos, ← integral_sub (integrable_tanh μ b) (integrable_tanh μ a),
    integral_pos_iff_support_of_nonneg_ae (hlt.mono fun _ hy => (sub_pos.mpr hy).le)
      ((integrable_tanh μ b).sub (integrable_tanh μ a))]
  rw [show μ (Function.support _) = 1 from
    (measure_congr (eventuallyEqSet_univ.mpr
      (hlt.mono fun _ hy => (sub_pos.mpr hy).ne'))).trans measure_univ]
  exact one_pos

theorem sampled_nonneg (h2 : CriticalFK.S22.U11_7b) (n : ℕ+) :
    ∀ᵐ y ∂S22.sampledDistanceLaw n, 0 ≤ y :=
  (ae_map_iff (h2.1 n).1.aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun _ => Nat.cast_nonneg _)

theorem U11_7g_of (h1 : CriticalFK.S22.E11_22) (h2 : CriticalFK.S22.E11_23)
    (h3 : CriticalFK.S22.U11_7b) : CriticalFK.S22.U11_7g := by
  intro ξ D hD b s c hb hs hc hw
  obtain ⟨hpos, n₀, hn₀⟩ := h2 ξ D hD
  obtain ⟨hν, hνpos, -⟩ := h3.2.2 ξ D hD
  have hc' : (0 : ℝ) < c := hc
  have hlim (u : ℝ) : Tendsto (fun k => S22.calibrationResponse
      (S22.sampledDistanceLaw ⟨s k + 1, Nat.succ_pos _⟩) (u / b (s k))) atTop
      (𝓝 (S22.calibrationResponse (S22.targetDistanceLaw D) (u * c))) := by
    have hcont : Continuous fun y : ℝ => Real.tanh (u * y) :=
      tanh_continuous.comp (continuous_const.mul continuous_id)
    have := (h1 ξ D hD b s c hb hs hc hw).2.2
      (BoundedContinuousFunction.ofNormedAddCommGroup _ hcont 1 fun _ => abs_tanh_le _)
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at this
    rw [integral_map (by fun_prop) hcont.measurable.aestronglyMeasurable] at this
    convert this using 2 with k
    · rw [integral_map (by fun_prop) hcont.measurable.aestronglyMeasurable]
      simp only [S22.calibrationResponse]
      congr 1; ext y; congr 1; ring
    · simp only [S22.calibrationResponse]
      congr 1; ext y; congr 1; ring
  have hev : ∀ᶠ k in atTop, S22.calibrationResponse
      (S22.sampledDistanceLaw ⟨s k + 1, Nat.succ_pos _⟩) (S22.finiteCalibration D (s k)) =
      S22.calibrationResponse (S22.targetDistanceLaw D) 1 :=
    (hs.eventually_ge_atTop n₀).mono fun k hk => (hn₀ _ hk).2
  have (k : ℕ) := (h3.1 ⟨s k + 1, Nat.succ_pos _⟩).2.1
  rw [tendsto_order]
  constructor
  · intro u hu
    have hu1 : u * c < 1 := by rwa [← lt_div_iff₀ hc', one_div]
    filter_upwards [(tendsto_order.mp (hlim u)).2 _ (response_strict hνpos hu1), hev] with k h4 h5
    rw [← h5] at h4
    by_contra hn
    refine absurd h4 (not_lt.mpr (response_mono (sampled_nonneg h3 _) ?_))
    rw [le_div_iff₀ (hb _)]
    exact not_lt.mp hn
  · intro u hu
    have hu1 : 1 < u * c := by rwa [← div_lt_iff₀ hc', one_div]
    filter_upwards [(tendsto_order.mp (hlim u)).1 _ (response_strict hνpos hu1), hev] with k h4 h5
    rw [← h5] at h4
    by_contra hn
    refine absurd h4 (not_lt.mpr (response_mono (sampled_nonneg h3 _) ?_))
    rw [div_le_iff₀ (hb _)]
    exact not_lt.mp hn

end CriticalFK.P414
