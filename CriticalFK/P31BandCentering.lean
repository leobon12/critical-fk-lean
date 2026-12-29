import CriticalFK.P31JumpBands
import CriticalFK.P31CompensationBalance

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma levy_band_lintegral (c r ε δ : ℝ) (skew : Bool) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in jumpBand ε δ, f x ∂levyMeasure c r skew) =
      (∫⁻ x in jumpBand ε δ, f x ∂halfMeasure (c * positiveWeight skew r) r) +
        ∫⁻ x in jumpBand ε δ, f (-x) ∂halfMeasure c r := by
  rw [← lintegral_indicator (measurableSet_jumpBand ε δ),
    levy_lintegral _ _ _ (hf.indicator (measurableSet_jumpBand ε δ))]
  have he : (fun x => (jumpBand ε δ).indicator f (-x)) =
      (jumpBand ε δ).indicator (fun x => f (-x)) := by
    funext x
    have he : -x ∈ jumpBand ε δ ↔ x ∈ jumpBand ε δ := by simp [jumpBand]
    by_cases hx : x ∈ jumpBand ε δ
    · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h => hx (he.mp h)), indicator_of_notMem hx]
  rw [he, lintegral_indicator (measurableSet_jumpBand ε δ),
    lintegral_indicator (measurableSet_jumpBand ε δ)]

lemma half_band_positive (κ r ε δ : ℝ) :
    (∫⁻ x in jumpBand ε δ, ENNReal.ofReal x ∂halfMeasure κ r) =
      ∫⁻ x in Ioc ε δ, ENNReal.ofReal x ∂halfMeasure κ r := by
  rw [← lintegral_indicator (measurableSet_jumpBand ε δ),
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [half_ae_pos κ r] with x hx
  have he : x ∈ jumpBand ε δ ↔ x ∈ Ioc ε δ := by
    simp only [jumpBand, mem_setOf_eq, abs_of_pos hx, mem_Ioc]
  by_cases hmem : x ∈ Ioc ε δ
  · rw [indicator_of_mem (he.mpr hmem), indicator_of_mem hmem]
  · rw [indicator_of_notMem (fun h => hmem (he.mp h)), indicator_of_notMem hmem]

lemma half_band_negative (κ r ε δ : ℝ) :
    (∫⁻ x in jumpBand ε δ, ENNReal.ofReal (-x) ∂halfMeasure κ r) = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_of_ae (half_ae_pos κ r)] with x hx
  exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx.le)

lemma bandMark_mean {c ε δ : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ x, bandMark ε δ x ∂(levyMeasure c r skew).restrict (jumpBand ε δ)) =
      bandMean (halfMeasure (c * positiveWeight skew r) r) (Ioc ε δ) -
        bandMean (halfMeasure c r) (Ioc ε δ) := by
  letI := finite_jumpBand hc r skew (δ := δ) hε
  have hi := integrable_bounded_real (M := (levyMeasure c r skew).restrict (jumpBand ε δ))
    (measurable_bandMark ε δ) (bandMark_bound hδ.le)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  have hp : (∫⁻ x in jumpBand ε δ, ENNReal.ofReal (bandMark ε δ x) ∂levyMeasure c r skew) =
      ∫⁻ x in jumpBand ε δ, ENNReal.ofReal x ∂levyMeasure c r skew := by
    apply setLIntegral_congr_fun (measurableSet_jumpBand ε δ)
    intro x hx
    simp only [bandMark, indicator_of_mem hx, id_eq]
  have hn : (∫⁻ x in jumpBand ε δ, ENNReal.ofReal (-bandMark ε δ x) ∂levyMeasure c r skew) =
      ∫⁻ x in jumpBand ε δ, ENNReal.ofReal (-x) ∂levyMeasure c r skew := by
    apply setLIntegral_congr_fun (measurableSet_jumpBand ε δ)
    intro x hx
    simp only [bandMark, indicator_of_mem hx, id_eq]
  rw [hp, hn, levy_band_lintegral _ _ _ _ _ (f := fun x => ENNReal.ofReal x) measurable_id.ennreal_ofReal,
    levy_band_lintegral _ _ _ _ _ (f := fun x => ENNReal.ofReal (-x)) measurable_neg.ennreal_ofReal]
  simp only [neg_neg, half_band_negative, zero_add, add_zero, half_band_positive, bandMean]

lemma half_interval_first {κ r ε δ : ℝ} (hκ : 0 ≤ κ) (hr : 1 < r)
    (hε : 0 < ε) (hεδ : ε ≤ δ) :
    bandMean (halfMeasure κ r) (Ioc ε δ) =
      κ * ε ^ (1 - r) / (r - 1) - κ * δ ^ (1 - r) / (r - 1) := by
  have hδ := hε.trans_le hεδ
  have he : (∫⁻ x in Ioi ε, ENNReal.ofReal x ∂halfMeasure κ r) =
      (∫⁻ x in Ioc ε δ, ENNReal.ofReal x ∂halfMeasure κ r) +
        ∫⁻ x in Ioi δ, ENNReal.ofReal x ∂halfMeasure κ r := by
    rw [← Ioc_union_Ioi_eq_Ioi hεδ,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hfin : (∫⁻ x in Ioi ε, ENNReal.ofReal x ∂halfMeasure κ r) ≠ ⊤ := by
    have h := half_tail_power (q := 1) hκ hε hr
    simp only [Real.rpow_one] at h
    rw [h]
    exact ENNReal.ofReal_ne_top
  rw [he, ENNReal.add_ne_top] at hfin
  have hre := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hfin.1 hfin.2, half_tail_first hκ hr hε,
    half_tail_first hκ hr hδ] at hre
  unfold bandMean
  linarith

theorem band_centering {c ε δ : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hε : 0 < ε) (hεδ : ε ≤ δ) :
    (∫ x, bandMark ε δ x ∂(levyMeasure c r skew).restrict (jumpBand ε δ)) =
      cutoffDrift c r skew δ - cutoffDrift c r skew ε := by
  rw [bandMark_mean hc r skew hε (hε.trans_le hεδ)]
  rcases eq_or_lt_of_le r.property.1 with hr | hr
  · simp [← hr, positiveWeight_one, cutoffDrift]
  · rw [half_interval_first (mul_nonneg hc (positiveWeight_pos skew r).le) hr hε hεδ,
      half_interval_first hc hr hε hεδ, cutoffDrift_eq, cutoffDrift_eq]
    ring

end CriticalFK.P31
