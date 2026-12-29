import CriticalFK.S04Statements2
import CriticalFK.P94Tail
import CriticalFK.P94Convergence
import CriticalFK.P47Shift
import LQGMetric.Papers.DFGPS.P3_10Moment

/-! Lemma 4.2, pages 35 and 36: a moment of order 3/4 of the normalized bulk mass, uniformly
near the critical parameter, and for the critical mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P94

/-- The normalized mass in the notation of Section 4 is a value of S01's normalized measure. -/
lemma mass_eq_normalized (γ : ℝ) {U : Window} (h : Fld U) (A : Set ℂ) :
    qArea γ h A / ENNReal.ofReal (2 * S04.gap γ) = S01.normalizedChaos γ h A := by
  rw [S01.normalizedChaos, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rfl

theorem subcritical_moment (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ico (1 : ℝ) 2,
      ∫⁻ h, S01.normalizedChaos γ h (Metric.closedBall z r) ^ (3 / 4 : ℝ)
        ∂S01.diskLaw z R ≤ C := by
  let _ := P58.diskLaw_probability z R
  obtain ⟨s, hs, hsR⟩ := exists_between hrR
  obtain ⟨a, ha, -⟩ := P58.ceilings_of_ceiling P05.U2_1_Ceiling_proved z R (hr.trans hrR)
    (Metric.closedBall z s) (isCompact_closedBall z s) (Metric.closedBall_subset_ball hsR)
  obtain ⟨C, hC, ht⟩ := mass_tail ha (cutoff_test z hr hs)
  refine ⟨ENNReal.ofReal (LQGMetric.DFGPS.momBd (3 / 4) (9 / 10) C 1), ENNReal.ofReal_lt_top,
    fun γ hγ => ?_⟩
  have hδ : 0 < 2 - γ := sub_pos.2 hγ.2
  apply LQGMetric.DFGPS.lintegral_rpow_le_of_tail _ _ (by norm_num) (by norm_num) hC le_rfl
  intro t ht1
  refine (measure_mono ?_).trans (ht (2 - γ) ⟨hδ, by linarith [hγ.1]⟩ t ht1)
  intro h hh
  change ENNReal.ofReal t < _ at hh
  have h1 := hh.trans_le (mass_le_cutoff hr hs hsR (P47.normalizedChaos_local hγ.2 h))
  have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h1
  rw [S01.normalizedChaos, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, inv_mul_eq_div,
    lt_div_iff₀ (by linarith)] at h2
  change 2 * (2 - γ) * t < ∫ x, cutoff z hr hs x ∂qArea (2 - (2 - γ)) h
  rw [sub_sub_cancel]
  linarith

theorem L4_2_subcritical_of : CriticalFK.S04.L4_2_subcritical := by
  intro z r R hr hrR
  obtain ⟨C, hC, h⟩ := subcritical_moment z hr hrR
  refine ⟨3 / 4, 9 / 5, by norm_num, ⟨?_, by norm_num⟩, C, hC, fun γ hγ => ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · simp only [mass_eq_normalized]
    exact h γ ⟨by linarith [hγ.1], hγ.2⟩

/-- A sequence of parameters inside the uniform window. -/
lemma nearParameter_left : Tendsto S01.nearParameter atTop (𝓝[<] (2 : ℝ)) :=
  tendsto_nhdsWithin_iff.2
    ⟨P47.nearParameter_tendsto, Eventually.of_forall fun n => (P47.nearParameter_mem n).2⟩

lemma nearParameter_window (n : ℕ) : S01.nearParameter n ∈ Ico (1 : ℝ) 2 := by
  refine ⟨?_, (P47.nearParameter_mem n).2⟩
  unfold S01.nearParameter
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  linarith

theorem L4_2_critical_of : CriticalFK.S04.L4_2_critical := by
  intro z r R hr hrR M _ hMf hM
  obtain ⟨C, hC, h⟩ := subcritical_moment z hr hrR
  refine ⟨3 / 4, by norm_num, lt_of_le_of_lt ?_ hC⟩
  simp only [mass_eq_normalized] at hM
  exact fatou_moment
    (X := fun n h => S01.normalizedChaos (S01.nearParameter n) h (Metric.closedBall z r))
    (fun n => ((Measure.measurable_coe measurableSet_closedBall).comp
      (P47.measurable_normalizedChaos _ _)).aemeasurable) hMf
    ((inMeasure_of_inProbability hM).comp nearParameter_left) (by norm_num)
    (fun n => h _ (nearParameter_window n))

theorem L4_2_critical_mass_of : CriticalFK.S04.L4_2_critical_mass := by
  intro z r R hr hrR
  obtain ⟨s, hs, hsR⟩ := exists_between hrR
  obtain ⟨C, hC, h⟩ := subcritical_moment z (hr.trans hs) hsR
  refine ⟨3 / 4, by norm_num, lt_of_le_of_lt ?_ hC⟩
  let f := cutoff z hr hs
  have hlim := ((E2_1_proved.2 z R (hr.trans hrR)).2.2.1 f (cutoff_testIn z hr hs hsR)).2.2
  have hn (μ : Measure ℂ) : 0 ≤ ∫ x, f x ∂μ := integral_nonneg (cutoff_test z hr hs).2
  calc
    _ ≤ ∫⁻ h, ENNReal.ofReal (∫ x, f x ∂S01.criticalChaos h) ^ (3 / 4 : ℝ)
        ∂S01.diskLaw z R :=
      lintegral_mono fun h => ENNReal.rpow_le_rpow
        (mass_le_cutoff hr hs hsR (P47.criticalChaos_local h)) (by norm_num)
    _ ≤ C := by
      refine fatou_moment (X := fun n h => ENNReal.ofReal
          (∫ x, f x ∂S01.normalizedChaos (S01.nearParameter n) h)) (fun n => ?_)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) ?_ (by norm_num) (fun n => ?_)
      · exact (P47.measurable_integral_normalizedChaos _ _
          f.continuous.measurable).ennreal_ofReal.aemeasurable
      · simp only [ENNReal.toReal_ofReal (hn _)]
        exact hlim.comp nearParameter_left
      · refine le_trans (lintegral_mono fun h => ENNReal.rpow_le_rpow
          (cutoff_le_mass hr hs hsR (P47.normalizedChaos_local (nearParameter_window n).2 h))
          (by norm_num)) (h _ (nearParameter_window n))

end CriticalFK.P94
