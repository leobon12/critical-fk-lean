import CriticalFK.P601Basic
import CriticalFK.P90InverseGamma

/-! P601: size-biasing the ordinary disk area by its area mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P601
open S04 S49

theorem mass_integral {l : ℝ} (hl : 0 < l) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (mass 2 h).toReal ∂discLaw 2 l =
      ∫⁻ d, (d.2.1 : Measure ℂ) univ * F ((d.2.1 : Measure ℂ) univ).toReal ∂diskLaw 2 l := by
  have hm : Measurable fun d : DiskState × ℂ => F ((d.1.2.1 : Measure ℂ) univ).toReal :=
    hF.comp ((P91.measurable_mass.comp measurable_fst.snd.fst).ennreal_toReal)
  have hmF : Measurable (fun h : PField => F (mass 2 h).toReal) :=
    hF.comp measurable_mass.ennreal_toReal
  rw [discLaw, lintegral_map' hmF.aemeasurable
    (chart_critical hl).1]
  calc
    _ = ∫⁻ d, F ((d.1.2.1 : Measure ℂ) univ).toReal ∂markedDisk 2 l :=
      lintegral_congr_ae ((marked_mass hl).mono fun d hd => by rw [hd])
    _ = _ := by
      rw [markedDisk, Measure.lintegral_bind
        (P607.measurable_finite_graph (m := fun d : DiskState => d.2.1)
          measurable_snd.fst).aemeasurable hm.aemeasurable]
      apply lintegral_congr
      intro d
      rw [lintegral_map hm measurable_prodMk_left]
      change (∫⁻ _ : ℂ, F ((d.2.1 : Measure ℂ) univ).toReal ∂(d.2.1 : Measure ℂ)) = _
      rw [lintegral_const, mul_comm]

theorem area_density {l : ℝ} (hl : 0 < l) :
    (discLaw 2 l).map (fun h => (mass 2 h).toReal) =
      volume.withDensity (fun v => ENNReal.ofReal v * areaDensity 1 l v) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_mass.ennreal_toReal, mass_integral hl hF]
  have hm : Measurable (fun v : ℝ => ENNReal.ofReal v * F v) := measurable_id.ennreal_ofReal.mul hF
  have hreal : Measurable (fun d : DiskState => (d.2.1 : Measure ℂ).real univ) :=
    (P91.measurable_mass.comp measurable_snd.fst).ennreal_toReal
  have md : Measurable (fun v : ℝ => ENNReal.ofReal v * areaDensity 1 l v) :=
    measurable_id.ennreal_ofReal.mul (P90.measurable_areaDensity 1 l)
  have he : (∫⁻ d, (d.2.1 : Measure ℂ) univ * F ((d.2.1 : Measure ℂ) univ).toReal ∂diskLaw 2 l) =
      ∫⁻ v, ENNReal.ofReal v * F v ∂diskAreaLaw 1 l := by
    rw [← (P430.disk_limit l hl).2.2.1,
      lintegral_map hm hreal]
    apply lintegral_congr
    intro d
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he, diskAreaLaw, lintegral_withDensity_eq_lintegral_mul _
    (P90.measurable_areaDensity 1 l) hm,
    lintegral_withDensity_eq_lintegral_mul _
      md hF]
  apply lintegral_congr
  intro v
  change areaDensity 1 l v * (ENNReal.ofReal v * F v) =
    (ENNReal.ofReal v * areaDensity 1 l v) * F v
  ac_rfl

#print axioms area_density
end CriticalFK.P601
