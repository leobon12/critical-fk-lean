import CriticalFK.P41Measurability
import MoT.S04L4D

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

lemma brown_mp_neg : MeasurePreserving (fun w : MoT.HalfPath => -w) brownLaw brownLaw := by
  simpa only [MoT.S04L1.wiener_eq'] using MoT.S04L4.mp_neg

lemma lintegral_rhoPath (δ R : ℝ) {G : MoT.HalfPath → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G (rhoPath δ R w) ∂brownLaw = MoT.S04L1.E1 1 δ R G :=
  brown_mp_neg.lintegral_comp (hG.comp (MoT.S04L1.measurable_lin_right 1 δ R))

lemma path_event_lintegral (δ R : ℝ) (t : ℝ≥0) {A : Set MoT.HalfPath}
    (hA : MeasurableSet A) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w in rhoPath δ R ⁻¹' A, f (rhoPath δ R w t) ∂brownLaw =
      MoT.S04L1.E1 1 δ R (A.indicator (fun w => f (w t))) := by
  rw [← lintegral_indicator (measurable_rhoPath δ R hA)]
  have he : (fun w => (rhoPath δ R ⁻¹' A).indicator
      (fun w => f (rhoPath δ R w t)) w) = fun w => A.indicator (fun p => f (p t)) (rhoPath δ R w) := by
    funext w
    by_cases hw : rhoPath δ R w ∈ A
    · rw [indicator_of_mem (show w ∈ rhoPath δ R ⁻¹' A from hw), indicator_of_mem hw]
    · rw [indicator_of_notMem (show w ∉ rhoPath δ R ⁻¹' A from hw), indicator_of_notMem hw]
  rw [he]
  exact lintegral_rhoPath δ R ((hf.comp (MoT.S04L1.measurable_eval t)).indicator hA)

lemma path_event_integral (δ R : ℝ) (t : ℝ≥0) {A : Set MoT.HalfPath}
    (hA : MeasurableSet A) {f : ℝ → ℝ} (hf : Measurable f)
    (hpos : ∀ w ∈ A, 0 ≤ f (w t)) :
    ∫ w in rhoPath δ R ⁻¹' A, f (rhoPath δ R w t) ∂brownLaw =
      (MoT.S04L1.E1 1 δ R (A.indicator (fun w => ENNReal.ofReal (f (w t))))).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae ?_ ?_, path_event_lintegral δ R t hA hf.ennreal_ofReal]
  · filter_upwards [ae_restrict_mem (measurable_rhoPath δ R hA)] with w hw
    exact hpos _ hw
  · exact (hf.comp ((MoT.S04L1.measurable_eval t).comp (measurable_rhoPath δ R))).aestronglyMeasurable

lemma killed_lintegral {δ a T R : ℝ} (hT : a < T) (hR : 0 < R)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w in brownAlive δ a T R, f (brownRho δ a R w T) ∂brownLaw =
      ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (MoT.S04L1.pKill 1 δ (T - a) R y) * f y := by
  have ht : 0 < (T - a).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hT)
  have he : (fun w => (brownAlive δ a T R).indicator
      (fun w => f (brownRho δ a R w T)) w) =
      fun w => (MoT.S04L1.alive (T - a).toNNReal).indicator
        (fun p : MoT.HalfPath => f (p (T - a).toNNReal)) (rhoPath δ R w) := by
    funext w
    rw [alive_eq_preimage hT.le]
    by_cases hw : rhoPath δ R w ∈ MoT.S04L1.alive (T - a).toNNReal
    · rw [indicator_of_mem (show w ∈ rhoPath δ R ⁻¹' MoT.S04L1.alive (T - a).toNNReal from hw), indicator_of_mem hw,
        rho_eq_path w hT.le]
    · rw [indicator_of_notMem (show w ∉ rhoPath δ R ⁻¹' MoT.S04L1.alive (T - a).toNNReal from hw), indicator_of_notMem hw]
  have hG : Measurable ((MoT.S04L1.alive (T - a).toNNReal).indicator
      (fun p : MoT.HalfPath => f (p (T - a).toNNReal))) :=
    (hf.comp (MoT.S04L1.measurable_eval _)).indicator (MoT.S04L1.measurableSet_alive _)
  rw [← lintegral_indicator (measurableSet_alive δ a T R), he,
    lintegral_rhoPath δ R hG,
    MoT.S04L1.E1_killed (by norm_num : (0 : ℝ) < 1) δ hR ht hf,
    Real.toNNReal_of_nonneg (sub_nonneg.mpr hT.le)]
  rfl

lemma killed_map {δ t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    ((brownLaw.restrict (brownAlive δ 0 t R)).map
      (fun w => brownRho δ 0 R w t)) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun y => ENNReal.ofReal (MoT.S04L1.pKill 1 δ t R y)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_rho δ 0 R t), killed_lintegral ht hR hf,
    lintegral_withDensity_eq_lintegral_mul _ (MoT.S04L1.measurable_pKill 1 δ t R).ennreal_ofReal hf]
  simp only [sub_zero]
  rfl

end CriticalFK.P41
