import CriticalFK.P709Base

/-! The affine log-area change of variables and the area window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P709
open S49 P602

theorem affine_volume (b : ℝ) :
    (volume : Measure ℝ).map (fun t => (t - b) / 2) = (2 : ℝ≥0∞) • volume := by
  have hdiv : Measurable (fun t : ℝ => t / 2) := measurable_id.div_const 2
  have hsub : Measurable (fun t : ℝ => t - b) := measurable_id.sub_const b
  have hmap := Measure.map_map (μ := (volume : Measure ℝ)) hdiv hsub
  rw [map_sub_right_eq_self] at hmap
  calc
    _ = (volume : Measure ℝ).map (fun t => t / 2) := hmap.symm
    _ = _ := by
      simpa [div_eq_mul_inv] using
        (Real.map_volume_mul_right (a := (2 : ℝ)⁻¹) (by norm_num))

theorem windowHeight_law :
    ((volume : Measure ℝ).prod S01.shapeLaw).map windowHeight = heightLaw := by
  have hskew : MeasurePreserving
      (fun p : S01.ShapeSample × ℝ => (p.1, (p.2 - logTotal p.1) / 2))
      (S01.shapeLaw.prod volume) (S01.shapeLaw.prod ((2 : ℝ≥0∞) • volume)) :=
    (MeasurePreserving.id S01.shapeLaw).skew_product
      ((measurable_snd.sub (measurable_logTotal.comp measurable_fst)).div_const 2)
      (Eventually.of_forall fun ω => affine_volume (logTotal ω))
  exact (Measure.measurePreserving_swap.comp
    (hskew.comp Measure.measurePreserving_swap)).map_eq

theorem height_window_preimage :
    windowHeight ⁻¹' {p : ℝ × S01.ShapeSample |
      2 * p.1 + logTotal p.2 ∈ Icc (0 : ℝ) 1} = Icc (0 : ℝ) 1 ×ˢ univ := by
  ext p
  have he : 2 * ((p.1 - logTotal p.2) / 2) + logTotal p.2 = p.1 := by ring
  simp only [mem_preimage, mem_ofPred_eq, windowHeight, he, mem_prod, mem_univ, and_true]

theorem height_window_law :
    ((volume.restrict (Icc (0 : ℝ) 1)).prod S01.shapeLaw).map windowHeight =
      heightLaw.restrict {p : ℝ × S01.ShapeSample |
        2 * p.1 + logTotal p.2 ∈ Icc (0 : ℝ) 1} := by
  have hs : MeasurableSet {p : ℝ × S01.ShapeSample |
      2 * p.1 + logTotal p.2 ∈ Icc (0 : ℝ) 1} :=
    ((measurable_fst.const_mul 2).add
      (measurable_logTotal.comp measurable_snd)) measurableSet_Icc
  rw [← windowHeight_law, Measure.restrict_map measurable_windowHeight hs,
    height_window_preimage, ← Measure.restrict_prod_eq_prod_univ]

theorem mass_log_height : ∀ᵐ p ∂heightLaw,
    (mass 2 (twoEndedAt p)).toReal = Real.exp (2 * p.1 + logTotal p.2) := by
  have hb := (Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := S01.shapeLaw)).ae baseMass_eq
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := S01.shapeLaw)).ae total_positiveFinite
  filter_upwards [hb, hp] with p hb hp
  rw [mass_twoEndedAt, hb, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.exp_add, logTotal,
    Real.exp_log (ENNReal.toReal_pos hp.1.ne' hp.2.ne)]

theorem height_area_window :
    ((volume.restrict (Icc (0 : ℝ) 1)).prod S01.shapeLaw).map windowHeight =
      heightLaw.restrict (twoEndedAt ⁻¹' {h | (mass 2 h).toReal ∈ Icc 1 (Real.exp 1)}) := by
  rw [height_window_law]
  apply Measure.restrict_congr_set
  filter_upwards [mass_log_height] with p hp
  simp only [mem_ofPred_eq, mem_preimage, hp, mem_Icc, Real.one_le_exp_iff, Real.exp_le_exp]

theorem Gap3_of : P602.Gap3 := Gap3_from_height_window height_area_window

end CriticalFK.P709
