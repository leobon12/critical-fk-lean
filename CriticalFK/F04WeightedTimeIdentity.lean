import CriticalFK.F04StoppedTimeIntegral
import CriticalFK.F04DriftBudget

/-! # Integrating the conditional harmonic weight over time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Markov

theorem boxExit_weighted_time {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) (T : ℝ≥0) :
    (∫ w, (boxExit z a b T w : ℝ) * killedPower 2 (z + w.val (boxExit z a b T w)) ∂P) =
      ∫ w, driftIntegral (killedPower 2) z (boxExit z a b T w) w ∂P := by
  letI := hP.1
  let τ := boxExit z a b T
  let H : CadlagPath → ℝ := fun w => killedPower 2 (z + w.val (τ w))
  let F : ℝ × CadlagPath → ℝ := fun p => if p.1.toNNReal < τ p.2 then H p.2 else 0
  let G : ℝ × CadlagPath → ℝ := fun p =>
    if p.1.toNNReal < τ p.2 then killedPower 2 (z + p.2.val p.1.toNNReal) else 0
  have hmτ : Measurable τ := measurable_boxExit (raw_increment_filtration hP) z a b T
  have hmH : Measurable H := (measurable_killedPower 2).comp
    (measurable_const.add (measurable_cadlag_evaluation.comp (measurable_id.prodMk hmτ)))
  have hcond : MeasurableSet {p : ℝ × CadlagPath | p.1.toNNReal < τ p.2} :=
    measurableSet_lt measurable_fst.real_toNNReal (hmτ.comp measurable_snd)
  have hmF : Measurable F := Measurable.ite hcond (hmH.comp measurable_snd) measurable_const
  have hmG : Measurable G := Measurable.ite hcond
    (measurable_real_observable (measurable_killedPower 2) z) measurable_const
  haveI : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (T : ℝ))) := by
    rw [uIoc_of_le T.coe_nonneg]
    infer_instance
  have hiF : Integrable F ((volume.restrict (uIoc (0 : ℝ) (T : ℝ))).prod P) := by
    apply ((integrable_stopped_power hP ha hz T 2).abs.comp_snd
      (volume.restrict (uIoc (0 : ℝ) (T : ℝ)))).mono' hmF.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      change |if p.1.toNNReal < τ p.2 then H p.2 else 0| ≤ |H p.2|
      split_ifs
      · exact le_rfl
      · simpa only [abs_zero] using (abs_nonneg (H p.2))
  have hiG : Integrable G ((volume.restrict (uIoc (0 : ℝ) (T : ℝ))).prod P) := by
    apply Semigroup.bounded_integrable hmG (C := (a ^ 2)⁻¹)
    intro p
    dsimp [G]
    split_ifs with hp
    · exact killedPower_on_box_bound 2 ha (boxExit_before z a b T p.2 hp)
    · simp only [abs_zero]
      positivity
  have hswapF := intervalIntegral_integral_swap (f := fun r w => F (r, w)) hiF
  have hswapG := intervalIntegral_integral_swap (f := fun r w => G (r, w)) hiG
  have hFG (r : ℝ) : (∫ w, F (r, w) ∂P) = ∫ w, G (r, w) ∂P := by
    have hs : MeasurableSet {w | r.toNNReal < τ w} := measurableSet_lt measurable_const hmτ
    change (∫ w, ({w | r.toNNReal < τ w}.indicator H) w ∂P) =
      ∫ w, ({w | r.toNNReal < τ w}.indicator (fun w => killedPower 2 (z + w.val r.toNNReal))) w ∂P
    rw [integral_indicator hs, integral_indicator hs]
    exact boxExit_harmonic_survival_integral hP ha hz T r.toNNReal
  have hFtime (w : CadlagPath) : (∫ r in (0 : ℝ)..(T : ℝ), F (r, w)) = (τ w : ℝ) * H w := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      integral_before_time (boxExit_le z a b T w) (fun _ => H w)
  have hGtime (w : CadlagPath) : (∫ r in (0 : ℝ)..(T : ℝ), G (r, w)) =
      driftIntegral (killedPower 2) z (τ w) w :=
    integral_before_time (boxExit_le z a b T w) (fun r => killedPower 2 (z + w.val r.toNNReal))
  calc
    (∫ w, (τ w : ℝ) * H w ∂P) = ∫ w, (∫ r in (0 : ℝ)..(T : ℝ), F (r, w)) ∂P := by
      simp only [hFtime]
    _ = ∫ r in (0 : ℝ)..(T : ℝ), (∫ w, F (r, w) ∂P) := hswapF.symm
    _ = ∫ r in (0 : ℝ)..(T : ℝ), (∫ w, G (r, w) ∂P) := by simp only [hFG]
    _ = ∫ w, (∫ r in (0 : ℝ)..(T : ℝ), G (r, w)) ∂P := hswapG
    _ = ∫ w, driftIntegral (killedPower 2) z (τ w) w ∂P := by simp only [hGtime]

#print axioms boxExit_weighted_time

end CriticalFK.F04.Localization
