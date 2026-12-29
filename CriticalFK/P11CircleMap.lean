import CriticalFK.P11CircleRuleBasics
import MoT.S03A4

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P11
open MoT.Anc

/-- A conformal map can be read measurably under every measure carried by
its domain, irrespective of its chosen values outside the domain. -/
theorem conformal_aemeasurable {U V : Window} {F : ℂ → ℂ} (hF : Conf F V U)
    {μ : Measure ℂ} (hμ : μ (points V)ᶜ = 0) : AEMeasurable F μ := by
  let Fm := (points V).piecewise F fun _ => 0
  have hm : Measurable Fm := ContinuousOn.measurable_piecewise hF.diff.continuousOn
    continuousOn_const V.isOpen.measurableSet
  apply hm.aemeasurable.congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with z hz
  exact piecewise_eq_of_mem _ _ _ (not_not.1 hz)

theorem conformal_map_image {U V : Window} {F : ℂ → ℂ} (hF : Conf F V U)
    {μ : Measure ℂ} (hμ : μ (points V)ᶜ = 0) {B : Set ℂ}
    (hB : B ⊆ points V) (hBm : MeasurableSet B) : (μ.map F) (F '' B) = μ B := by
  rw [Measure.map_apply_of_aemeasurable (conformal_aemeasurable hF hμ) (hBm.image_of_continuousOn_injOn (hF.diff.continuousOn.mono hB) (hF.inj.mono hB))]
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with z hz
  have hzV := not_not.1 hz
  apply propext
  change F z ∈ F '' B ↔ z ∈ B
  constructor
  · rintro ⟨w, hw, he⟩
    exact (hF.inj (hB hw) hzV he) ▸ hw
  · exact fun hz => mem_image_of_mem F hz

theorem measure_ext_window {V : Window} {μ ν : Measure ℂ}
    (hμ : μ (points V)ᶜ = 0) (hν : ν (points V)ᶜ = 0)
    (he : ∀ B ⊆ points V, MeasurableSet B → μ B = ν B) : μ = ν := by
  have hμr : μ.restrict (points V) = μ := Measure.restrict_eq_self_of_ae_mem
    ((measure_eq_zero_iff_ae_notMem.1 hμ).mono fun _ h => not_not.1 h)
  have hνr : ν.restrict (points V) = ν := Measure.restrict_eq_self_of_ae_mem
    ((measure_eq_zero_iff_ae_notMem.1 hν).mono fun _ h => not_not.1 h)
  rw [← hμr, ← hνr]
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact he _ inter_subset_right (hB.inter V.isOpen.measurableSet)

/-- The two canonical area limits agree in each chart, by their exact
pushforward identities. -/
theorem chart_areaLimit_eq {γ : ℝ} {U V : Window} {h : Fld U}
    (hr : AreaRule γ U h) (ha : qArea γ h = areaLimit γ h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) {F : ℂ → ℂ} (hF : Conf F V U)
    (hlim : AreaLimit γ (chg γ V F (h + regular U u))
      (areaLimit γ (chg γ V F (h + regular U u))))
    (hmap : (areaLimit γ (chg γ V F (h + regular U u))).map F =
      (weight (areaLimit γ h) (fun z => Real.exp (γ * u z))).restrict (F '' points V)) :
    qArea γ (chg γ V F (h + regular U u)) = areaLimit γ (chg γ V F (h + regular U u)) := by
  have hR := hr u hu V F hF
  apply measure_ext_window hR.1.1 hlim.1
  intro B hB hBm
  rw [hR.2.2 B hB hBm, ha, ← conformal_map_image hF hlim.1 hB hBm, hmap,
    Measure.restrict_apply (hBm.image_of_continuousOn_injOn (hF.diff.continuousOn.mono hB) (hF.inj.mono hB)),
    inter_eq_left.2 (image_mono hB), weight, withDensity_apply _ (hBm.image_of_continuousOn_injOn (hF.diff.continuousOn.mono hB) (hF.inj.mono hB))]

end CriticalFK.P11
