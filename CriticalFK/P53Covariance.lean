import CriticalFK.P53Chart
import CriticalFK.P53Weights
import CriticalFK.P53LocalClass

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03A2

theorem normalizedChaos_map_conf {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : Fld U}
    (H : MoT.Sk03.AreaGood γ h) :
    (normalizedChaos γ (MoT.chg γ V f h)).map f = normalizedChaos γ h := by
  have hm := aemeasurable_on_support (qArea_localMeasure γ (MoT.chg γ V f h)).1
    hf.1.continuousOn
  have he := map_eq_of_conf_values hf
    (qArea_localMeasure γ (MoT.chg γ V f h)).1 (qArea_localMeasure γ h).1
    (MoT.S03A4.area_chart hγ H hf.conf).2
  simp only [normalizedChaos, Measure.map_smul _ hm, he]

theorem criticalChaos_conf_of_limits {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {h : Fld U}
    (H : ChaosSequenceLimit chaosSubsequence h (criticalChaos h))
    (H' : ChaosSequenceLimit chaosSubsequence (MoT.chg 2 V f h)
      (criticalChaos (MoT.chg 2 V f h)))
    (hg : ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h)
    (hg' : ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) (MoT.chg 2 V f h)) :
    (criticalChaos (MoT.chg 2 V f h)).map f = criticalChaos h := by
  have hv := vague_weight_tendsto_zero
    (fun n => normalizedChaos_localMeasure (nearParameter_mem _).2 (MoT.chg 2 V f h))
    ((chaosSequenceLimit_iff _ _ _).1 H') criticalCharge_tendsto
    (MoT.S03A4.area_isChart hf.conf).contL
  have hv' : Vg (points V)
      (fun n => normalizedChaos (nearParameter (chaosSubsequence n))
        (MoT.chg (nearParameter (chaosSubsequence n)) V f h))
      (criticalChaos (MoT.chg 2 V f h)) := by
    simpa only [normalizedChaos_charge_difference hf.conf (nearParameter_mem _) h (hg' _)] using hv
  have hm := vague_map_conf hf
    (fun n => (normalizedChaos_localMeasure (nearParameter_mem _).2 _).1) hv'
  have hm' : Vg (points U)
      (fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h)
      ((criticalChaos (MoT.chg 2 V f h)).map f) := by
    simpa only [normalizedChaos_map_conf hf (nearParameter_mem _) (hg _)] using hm
  exact Vg.unique U.isOpen hm' ((chaosSequenceLimit_iff _ _ _).1 H)

theorem localMeasure_eq_zero_of_empty {U : Window} (he : points U = ∅)
    {μ : Measure ℂ} (H : LocalMeasure U μ) : μ = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  simpa only [he, compl_empty] using H.1

theorem criticalChaos_limit_of_good {U : Window} {h : Fld U}
    (H : GoodChaos U (criticalChaos h)) :
    ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
  by_cases he : (points U).Nonempty
  · apply criticalChaos_limit_of_ne_zero
    intro hz
    have hp := H.2.2 (points U) U.isOpen subset_rfl he
    simpa [hz] using hp
  · have he' : points U = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    refine ⟨H.1, fun φ hφ => ?_⟩
    have hz := localMeasure_eq_zero_of_empty he' H.1
    have hz' : ∀ n, normalizedChaos (nearParameter (chaosSubsequence n)) h = 0 :=
      fun n => localMeasure_eq_zero_of_empty he'
        (normalizedChaos_localMeasure (nearParameter_mem _).2 h)
    simpa only [hz, hz', integral_zero_measure] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- Fixed-chart critical covariance follows from the local critical-limit statement. -/
theorem E2_2_of (hL : CriticalFK.S01.L2_2) : CriticalFK.S01.E2_2 := by
  intro U V P hP hAC f hf
  letI : IsProbabilityMeasure P := hP
  have HL := hL U P hP hAC
  obtain ⟨hm, hAC'⟩ := HL.2.2.2 V f hf
  letI : IsProbabilityMeasure (P.map (MoT.chg 2 V f)) :=
    inferInstance
  have HL' := hL V (P.map (MoT.chg 2 V f)) inferInstance hAC'
  have hgood := HL.1.2.1
  have hgood' := ae_of_ae_map hm.aemeasurable HL'.1.2.1
  have harea : ∀ᵐ h ∂P, ∀ n,
      MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h := by
    exact ae_all_iff.2 fun n => localAC_areaGood hAC (nearParameter_mem _)
  have harea' : ∀ᵐ h ∂P, ∀ n,
      MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) (MoT.chg 2 V f h) := by
    have H : ∀ᵐ h ∂P.map (MoT.chg 2 V f), ∀ n,
        MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h :=
      ae_all_iff.2 fun n => localAC_areaGood hAC' (nearParameter_mem _)
    exact ae_of_ae_map hm.aemeasurable H
  filter_upwards [hgood, hgood', harea, harea'] with h hh hh' ha ha'
  exact criticalChaos_conf_of_limits hf (criticalChaos_limit_of_good hh)
    (criticalChaos_limit_of_good hh') ha ha'

end CriticalFK.P53
