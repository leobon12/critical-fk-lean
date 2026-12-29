import CriticalFK.P08L24Bootstrap
import CriticalFK.P08Corrections
import CriticalFK.P08StripStationarity
import MoT.S03A10AG
import MoT.Sk03JoinC

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal

namespace CriticalFK.P08

/-- Transfer any uniform disk power tail to all lateral strips. -/
theorem local_tails_of_disk_tails
    (hT : ∃ a γ₀ C t₀ : ℝ, 0 < a ∧ γ₀ ∈ Ioo 0 2 ∧ 0 ≤ C ∧ 1 ≤ t₀ ∧
      ∀ γ ∈ Ioo γ₀ 2, ∀ t : ℝ, t₀ ≤ t →
        diskLaw {h | ENNReal.ofReal t < F12.normalizedDiskMass γ h} ≤
          ENNReal.ofReal (C * t ^ (-a))) : F12.UniformLocalAreaTails := by
  obtain ⟨a, γ₀, C, T₀, ha, hγ₀, hC, hT₀, htail⟩ := hT
  obtain ⟨X, hXm, hXlaw, hLm, hLlaw, hXloc⟩ := pinned_radial
  obtain ⟨Z, R, hZm, hRm, hdec, hZg, hRh, C₀, b, hb, hRt⟩ := pinned_markov
  obtain ⟨D, hD, hDt⟩ := harmonicEnvelope_tail hb hRt
  let Z₀ : PlaneField → DiskField := fun h => restrictField (ballW 0 1) (Z h)
  have hZ₀m : Measurable Z₀ := (Lib.N2_3R.measurable_restrictField le_top).comp hZm
  have hZlaw : pinnedLaw.map Z₀ = diskLaw :=
    Lib.N25_2.map_eq_gffLaw_zero (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hZg
  let B : PlaneField → ℝ≥0∞ := fun h => radialEnvelope (X h)
  have hBm : Measurable B := radialEnvelope_measurable.comp hXm
  have hBfin : (∫⁻ h, B h ∂pinnedLaw) ≠ ⊤ := by
    rw [show (∫⁻ h, B h ∂pinnedLaw) =
      ∫⁻ v, radialEnvelope v ∂(pinnedLaw.map X) from
        (lintegral_map radialEnvelope_measurable hXm).symm, hXlaw]
    exact radialEnvelope_finite
  let E : ℝ := (∫⁻ h, B h ∂pinnedLaw).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  let K : ℝ := Real.exp 12
  have hK : 0 < K := Real.exp_pos _
  have hK1 : 1 ≤ K := Real.one_le_exp_iff.2 (by norm_num)
  let T : ℝ := max T₀ K
  have hT1 : 1 ≤ T := hT₀.trans (le_max_left _ _)
  have hTpos : 0 < T := zero_lt_one.trans_le hT1
  let σ : ℝ := min a 1
  have hσ : 0 < σ := lt_min ha zero_lt_one
  have hσa : σ ≤ a := min_le_left _ _
  have hσ1 : σ ≤ 1 := min_le_right _ _
  have hst : ∀ γ ∈ Ioo γ₀ 2, ∀ t : ℝ, T ^ 3 ≤ t →
      (gaussField ⊤ latC) {h | ENNReal.ofReal t < F12.normalizedStripMass γ (-3) h} ≤
        ENNReal.ofReal ((D * K + E + C) * t ^ (-(σ / 3))) := by
    intro γ hγ t ht
    have hγ' : γ ∈ Ioo 0 2 := ⟨hγ₀.1.trans hγ.1, hγ.2⟩
    have hGoodZ : ∀ᵐ h ∂pinnedLaw, AreaGood γ (Z₀ h) :=
      S03A10A.good_zb hγ' (gff_zero_iff.2 ⟨inferInstance, hZ₀m, hZg⟩)
    have hGoodL : ∀ᵐ h ∂pinnedLaw,
        AreaGood γ (restrictField deletedPlane (h - S03F3.radFld ⊤ (X h))) := by
      have hg := lateral_area_good hγ'
      rw [← hLlaw] at hg
      exact ae_of_ae_map hLm hg
    have hF : ∀ᵐ h ∂pinnedLaw,
        F12.normalizedStripMass γ (-3) (h - S03F3.radFld ⊤ (X h)) ≤
          (ENNReal.ofReal K * harmonicEnvelope R h) * B h *
            F12.normalizedDiskMass γ (Z₀ h) := by
      filter_upwards [hRh, hXloc, hGoodZ, hGoodL] with h hh hx hz hl
      obtain ⟨g, hg⟩ := hh
      exact negative_strip_comparison hγ' (hdec h) hg (X h) hx hz hl
        (fun z hz => le_harmonicEnvelope hg hz) (fun v hv => le_radialEnvelope (X h) hv)
    have hA : ∀ u, T ≤ u → pinnedLaw
        {h | ENNReal.ofReal u < ENNReal.ofReal K * harmonicEnvelope R h} ≤
          ENNReal.ofReal ((D * K) * u ^ (-σ)) := by
      intro u hu
      apply tail_weaken (mul_nonneg hD hK.le) hσ1 (hT1.trans hu)
      have h := scaled_tail hK zero_lt_one hDt u (by simpa using (le_max_right T₀ K).trans hu)
      simpa only [Real.rpow_one] using h
    have hB : ∀ u, T ≤ u → pinnedLaw {h | ENNReal.ofReal u < B h} ≤
        ENNReal.ofReal (E * u ^ (-σ)) := by
      intro u hu
      exact tail_weaken hE hσ1 (hT1.trans hu)
        (finite_mean_tail hBm hBfin (hTpos.trans_le hu))
    have hZ : ∀ u, T ≤ u → pinnedLaw
        {h | ENNReal.ofReal u < F12.normalizedDiskMass γ (Z₀ h)} ≤
          ENNReal.ofReal (C * u ^ (-σ)) := by
      intro u hu
      have hm : MeasurableSet {h | ENNReal.ofReal u < F12.normalizedDiskMass γ h} :=
        measurableSet_lt measurable_const (disk_mass_measurable γ)
      change pinnedLaw (Z₀ ⁻¹' {h | ENNReal.ofReal u < F12.normalizedDiskMass γ h}) ≤ _
      rw [← Measure.map_apply hZ₀m hm, hZlaw]
      exact tail_weaken hC hσa (hT1.trans hu)
        (htail γ hγ u ((le_max_left T₀ K).trans hu))
    have hm : MeasurableSet {h | ENNReal.ofReal t < F12.normalizedStripMass γ (-3) h} :=
      measurableSet_lt measurable_const (strip_mass_measurable γ (-3))
    rw [← hLlaw, Measure.map_apply_of_aemeasurable hLm hm]
    exact triple_product_tail (mul_nonneg hD hK.le) hE hC hT1 hA hB hZ hF t ht
  refine ⟨σ / 3, γ₀, D * K + E + C, T ^ 3, by positivity, hγ₀,
    by positivity, one_le_pow₀ hT1, ?_⟩
  intro γ hγ t ht
  have hTcube : T ≤ T ^ 3 := by nlinarith [sq_nonneg (T - 1)]
  have ht1 : 1 ≤ t := hT1.trans (hTcube.trans ht)
  constructor
  · have h := tail_weaken hC (show σ / 3 ≤ a by linarith) ht1
      (htail γ hγ t ((le_max_left T₀ K).trans (hTcube.trans ht)))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hD hK.le])
      (Real.rpow_nonneg (zero_le_one.trans ht1) _)
  · intro x
    exact (strip_tail_transfer ⟨hγ₀.1.trans hγ.1, hγ.2⟩ x (-3) t).trans (hst γ hγ t ht)

end CriticalFK.P08
