import CriticalFK.P08AreaTransfer
import MoT.S04C3D

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal

namespace CriticalFK.P08

theorem strip_mass_measurable (γ x : ℝ) : Measurable (F12.normalizedStripMass γ x) :=
  (((Measure.measurable_coe (S03A6B.measurableSet_band x)).comp
    (S04C3.meas_plane γ)).comp (S04C3.lat_meas γ ⊤)).div_const _

theorem lateral_area_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂gaussField ⊤ latC, AreaGood γ (restrictField deletedPlane h) :=
  ae_of_ae_map S03A6B.meas_rest.aemeasurable
    (S03A9A.area_good hγ S03A6B.loc_latD)

theorem dilation_band {x y : ℝ} {z : ℂ} (hz : z ∈ Anc.band x) :
    S03A6B.dil (Real.exp (y - x)) z ∈ Anc.band y := by
  change Real.exp y ≤ ‖S03A6B.dil _ z‖ ∧ ‖S03A6B.dil _ z‖ ≤ Real.exp (y + 1)
  rw [S03A6B.norm_dil (Real.exp_pos _)]
  have he1 : Real.exp y = Real.exp (y - x) * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (y + 1) = Real.exp (y - x) * Real.exp (x + 1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he1, he2]
  exact ⟨mul_le_mul_of_nonneg_left hz.1 (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le⟩

theorem strip_dilation_le {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (x y : ℝ) {h : PlaneField}
    (H : AreaGood γ (restrictField deletedPlane h)) :
    F12.normalizedStripMass γ x
      (S03F1.comp ⊤ (S03A6B.dil (Real.exp (y - x))) h) ≤
      F12.normalizedStripMass γ y h := by
  have hG := (S03A2M.area_add hγ H
    (S03A6B.lg_cont (γ := γ) S03A6B.del_ne0)).1
  rw [← S03A6B.latField_eq] at hG
  unfold F12.normalizedStripMass planeArea
  apply ENNReal.div_le_div_right
  rw [S03A6B.plane_lat _ (Real.exp_pos _),
    S03A6B.lat_comp S03A6B.del_ne0 (Real.exp_pos _) (S03A6B.conf_del (Real.exp_pos _)),
    (S03A4.area_chart hγ hG (S03A6B.conf_del (Real.exp_pos _))).2 _
      (band_deleted x) (S03A6B.measurableSet_band x), restrict_lateral]
  apply measure_mono
  rintro _ ⟨z, hz, rfl⟩
  exact dilation_band hz

/-- Every strip has the same tail bound as any chosen reference strip. -/
theorem strip_tail_transfer {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (x y t : ℝ) :
    (gaussField ⊤ latC) {h | ENNReal.ofReal t < F12.normalizedStripMass γ x h} ≤
      (gaussField ⊤ latC) {h | ENNReal.ofReal t < F12.normalizedStripMass γ y h} := by
  have hi := S03F3.symm_plane.1 (Real.exp (y - x) : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  change HasLawOn (gaussField ⊤ latC)
    (S03F1.comp ⊤ (S03A6B.dil (Real.exp (y - x)))) (gaussField ⊤ latC) at hi
  have hm : MeasurableSet {h | ENNReal.ofReal t < F12.normalizedStripMass γ x h} :=
    measurableSet_lt measurable_const (strip_mass_measurable γ x)
  conv_lhs => rw [← hi.2, Measure.map_apply_of_aemeasurable hi.1 hm]
  apply measure_mono_ae
  filter_upwards [lateral_area_good hγ] with h hh
  intro ht
  exact lt_of_lt_of_le ht (strip_dilation_le hγ x y hh)

end CriticalFK.P08
