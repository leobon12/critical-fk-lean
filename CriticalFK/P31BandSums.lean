import CriticalFK.P31BandCentering
import CriticalFK.P31TailGood

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma positive_band_integral (ν : Measure JumpSpace) {I : Set ℝ≥0}
    (hI : MeasurableSet I) (ε δ : ℝ) :
    (∫⁻ z in I ×ˢ jumpBand ε δ, ENNReal.ofReal z.2 ∂ν) =
      ∫⁻ z in I ×ˢ Ioc ε δ, ENNReal.ofReal z.2 ∂ν := by
  rw [← lintegral_indicator (hI.prod (measurableSet_jumpBand ε δ)),
    ← lintegral_indicator (hI.prod measurableSet_Ioc)]
  apply lintegral_congr
  intro z
  by_cases hx : 0 < z.2
  · have he : z ∈ I ×ˢ jumpBand ε δ ↔ z ∈ I ×ˢ Ioc ε δ := by
      simp only [mem_prod, jumpBand, mem_setOf_eq, abs_of_pos hx, mem_Ioc]
    by_cases hz : z ∈ I ×ˢ Ioc ε δ
    · rw [indicator_of_mem (he.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h => hz (he.mp h)), indicator_of_notMem hz]
  · have hz := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx)
    simp [Set.indicator, hz]

lemma negative_band_integral (ν : Measure JumpSpace) {I : Set ℝ≥0}
    (hI : MeasurableSet I) (ε δ : ℝ) :
    (∫⁻ z in I ×ˢ jumpBand ε δ, ENNReal.ofReal (-z.2) ∂ν) =
      ∫⁻ z in I ×ˢ Ico (-δ) (-ε), ENNReal.ofReal (-z.2) ∂ν := by
  rw [← lintegral_indicator (hI.prod (measurableSet_jumpBand ε δ)),
    ← lintegral_indicator (hI.prod measurableSet_Ico)]
  apply lintegral_congr
  intro z
  by_cases hx : z.2 < 0
  · have he : z ∈ I ×ˢ jumpBand ε δ ↔ z ∈ I ×ˢ Ico (-δ) (-ε) := by
      simp only [mem_prod, jumpBand, mem_setOf_eq, abs_of_neg hx, mem_Ico]
      constructor <;> rintro ⟨hI, h1, h2⟩ <;> exact ⟨hI, by linarith, by linarith⟩
    by_cases hz : z ∈ I ×ˢ Ico (-δ) (-ε)
    · rw [indicator_of_mem (he.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h => hz (he.mp h)), indicator_of_notMem hz]
  · have hz := ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_of_not_gt hx))
    simp [Set.indicator, hz]

lemma band_windowSum (ν : Measure JumpSpace) (ε δ : ℝ) (t : ℝ≥0) :
    windowSum (bandMark ε δ) (ν.restrict (univ ×ˢ jumpBand ε δ)) 0 t =
      (∫⁻ z in Ioc 0 t ×ˢ Ioc ε δ, ENNReal.ofReal z.2 ∂ν).toReal -
        (∫⁻ z in Ioc 0 t ×ˢ Ico (-δ) (-ε), ENNReal.ofReal (-z.2) ∂ν).toReal := by
  have hs : (Ioc 0 t ×ˢ univ) ∩ (univ ×ˢ jumpBand ε δ) = Ioc 0 t ×ˢ jumpBand ε δ := by
    ext z
    simp
  unfold windowSum poissonSum
  rw [Measure.restrict_restrict (measurableSet_Ioc.prod .univ), hs]
  have hp : (∫⁻ z in Ioc 0 t ×ˢ jumpBand ε δ, ENNReal.ofReal (bandMark ε δ z.2) ∂ν) =
      ∫⁻ z in Ioc 0 t ×ˢ jumpBand ε δ, ENNReal.ofReal z.2 ∂ν := by
    apply setLIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_jumpBand ε δ))
    intro z hz
    simp only [bandMark, indicator_of_mem hz.2, id_eq]
  have hn : (∫⁻ z in Ioc 0 t ×ˢ jumpBand ε δ, ENNReal.ofReal (-bandMark ε δ z.2) ∂ν) =
      ∫⁻ z in Ioc 0 t ×ˢ jumpBand ε δ, ENNReal.ofReal (-z.2) ∂ν := by
    apply setLIntegral_congr_fun (measurableSet_Ioc.prod (measurableSet_jumpBand ε δ))
    intro z hz
    simp only [bandMark, indicator_of_mem hz.2, id_eq]
  rw [hp, hn, positive_band_integral _ measurableSet_Ioc, negative_band_integral _ measurableSet_Ioc]

lemma band_windowSum_eq_sub {ν : Measure JumpSpace} (hgood : TailGood ν)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (t : ℝ≥0) :
    windowSum (bandMark ε δ) (ν.restrict (univ ×ˢ jumpBand ε δ)) 0 t =
      cutoffSum ν ε t - cutoffSum ν δ t := by
  rw [band_windowSum]
  have hp : (∫⁻ z in Ioc 0 t ×ˢ Ioi ε, ENNReal.ofReal z.2 ∂ν) =
      (∫⁻ z in Ioc 0 t ×ˢ Ioc ε δ, ENNReal.ofReal z.2 ∂ν) +
        ∫⁻ z in Ioc 0 t ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂ν := by
    rw [← Ioc_union_Ioi_eq_Ioi hεδ, prod_union,
      lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)]
    exact Disjoint.set_prod_right (Ioc_disjoint_Ioi le_rfl) _ _
  have hn : (∫⁻ z in Ioc 0 t ×ˢ Iio (-ε), ENNReal.ofReal (-z.2) ∂ν) =
      (∫⁻ z in Ioc 0 t ×ˢ Iio (-δ), ENNReal.ofReal (-z.2) ∂ν) +
        ∫⁻ z in Ioc 0 t ×ˢ Ico (-δ) (-ε), ENNReal.ofReal (-z.2) ∂ν := by
    rw [← Iio_union_Ico_eq_Iio (neg_le_neg hεδ), prod_union,
      lintegral_union (measurableSet_Ioc.prod measurableSet_Ico)]
    exact Disjoint.set_prod_right
      (show Disjoint (Iio (-δ)) (Ico (-δ) (-ε)) from
        disjoint_left.mpr fun x hx hy => (not_le_of_gt hx) hy.1) _ _
  have hpf := (hgood ε hε t).1
  have hnf := (hgood ε hε t).2
  rw [hp, ENNReal.add_ne_top] at hpf
  rw [hn, ENNReal.add_ne_top] at hnf
  unfold cutoffSum
  rw [hp, hn, ENNReal.toReal_add hpf.1 hpf.2, ENNReal.toReal_add hnf.1 hnf.2]
  ring

theorem compound_band_eq_sub {c ε δ : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    {ν : Measure JumpSpace} (hgood : TailGood ν) (hε : 0 < ε) (hεδ : ε ≤ δ) (t : ℝ≥0) :
    compound ((levyMeasure c r skew).restrict (jumpBand ε δ)) (bandMark ε δ)
      (ν.restrict (univ ×ˢ jumpBand ε δ)) t =
      compensatedSum c r skew ν ε t - compensatedSum c r skew ν δ t := by
  rw [compound, band_windowSum_eq_sub hgood hε hεδ, band_centering hc r skew hε hεδ]
  unfold compensatedSum
  ring

end CriticalFK.P31
