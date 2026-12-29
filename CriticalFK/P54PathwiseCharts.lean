import CriticalFK.P54SampleLocal
import CriticalFK.P51Locality
import MoT.S03S1A

/-! Pathwise chart transport of the fixed near-critical sequence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03S2 MoT.S03A2

theorem map_inverse_chart {U V : Window} {f : ℂ → ℂ} (hf : MoT.ConfOnto f V U)
    {μ : Measure ℂ} (hμ : LocalMeasure V μ) :
    (μ.map f).map (Function.invFunOn f (points V)) = μ := by
  have hm := P53.aemeasurable_on_support hμ.1 hf.1.continuousOn
  have hi := P53.aemeasurable_on_support (P53.localMeasure_map_conf hf hμ).1
    (P53.conf_inverse_cont hf)
  rw [hi.map_map_of_aemeasurable hm]
  calc
    _ = μ.map id := Measure.map_congr (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ.1] with z hz
      exact hf.2.injOn.leftInvOn_invFunOn (not_not.mp hz))
    _ = μ := Measure.map_id

theorem normalizedChaos_inverse_chart {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {h : Fld U} (H : MoT.Sk03.AreaGood γ h) :
    normalizedChaos γ (MoT.chg γ V f h) =
      (normalizedChaos γ h).map (Function.invFunOn f (points V)) := by
  rw [← P53.normalizedChaos_map_conf hf hγ H]
  exact (map_inverse_chart hf (P53.normalizedChaos_localMeasure hγ.2 _)).symm

theorem charge_two_difference {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.Conf f V U) (γ : ℝ) (h : Fld U) :
    MoT.chg 2 V f h = MoT.chg γ V f h +
      regular V (fun z => (MoT.Q 2 - MoT.Q γ) * Real.log ‖deriv f z‖) := by
  have hL := (MoT.S03A4.area_isChart hf).contL
  rw [P53.chg_charge_difference hf γ h, add_assoc,
    ← reg_add (f := fun z => (MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖)
      (g := fun z => (MoT.Q 2 - MoT.Q γ) * Real.log ‖deriv f z‖)
      (loc_cont (continuousOn_const.mul hL)) (loc_cont (continuousOn_const.mul hL))]
  have he : (fun z : ℂ => (MoT.Q γ - MoT.Q 2) * Real.log ‖deriv f z‖ +
      (MoT.Q 2 - MoT.Q γ) * Real.log ‖deriv f z‖) = fun _ => 0 := by
    funext z
    ring
  rw [he, Lib.N25_2.regular_zero, add_zero]

theorem areaGood_charge_two {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.Conf f V U) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {h : Fld U} (H : MoT.Sk03.AreaGood γ h) :
    MoT.Sk03.AreaGood γ (MoT.chg 2 V f h) := by
  rw [charge_two_difference hf γ h]
  exact (MoT.S03A2M.area_add hγ (MoT.S03A4.area_chart hγ H hf).1
    (continuousOn_const.mul (MoT.S03A4.area_isChart hf).contL)).1

theorem sequenceLimit_chart {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {h : Fld U} (H : P47.CriticalGood h) :
    ChaosSequenceLimit chaosSubsequence (MoT.chg 2 V f h)
      ((criticalChaos h).map (Function.invFunOn f (points V))) := by
  have hi := MoT.S03S1.confOnto_inv hf
  have hv := P53.vague_map_conf hi
    (fun n => (P53.normalizedChaos_localMeasure (P53.nearParameter_mem _).2 h).1)
    ((P53.chaosSequenceLimit_iff _ _ _).mp H.1)
  have hw := P53.vague_weight_tendsto_zero
    (fun n => P53.localMeasure_map_conf hi
      (P53.normalizedChaos_localMeasure (P53.nearParameter_mem _).2 h)) hv
    (by simpa only [neg_zero] using P53.criticalCharge_tendsto.neg)
    (MoT.S03A4.area_isChart hf.conf).contL
  apply (P53.chaosSequenceLimit_iff _ _ _).mpr
  convert hw using 1
  funext n
  rw [charge_two_difference hf.conf (nearParameter (chaosSubsequence n)) h,
    P47.normalizedChaos_add (u := fun z => (MoT.Q 2 - MoT.Q (nearParameter (chaosSubsequence n))) *
      Real.log ‖deriv f z‖) (P53.nearParameter_mem _) (MoT.S03A4.area_chart
      (P53.nearParameter_mem _) (H.2.2 n) hf.conf).1
      (continuousOn_const.mul (MoT.S03A4.area_isChart hf.conf).contL),
    normalizedChaos_inverse_chart hf (P53.nearParameter_mem _) (H.2.2 n)]
  congr 1
  funext z
  congr 2
  ring

theorem criticalChaos_chart {U V : Window} {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) {h : Fld U} (H : P47.CriticalGood h) :
    (criticalChaos (MoT.chg 2 V f h)).map f = criticalChaos h := by
  rw [P53.criticalChaos_eq (sequenceLimit_chart hf H)]
  have hi := MoT.S03S1.confOnto_inv hf
  have hm := P53.aemeasurable_on_support H.2.1.1.1 hi.1.continuousOn
  have hm' := P53.aemeasurable_on_support (P53.localMeasure_map_conf hi H.2.1.1).1
    hf.1.continuousOn
  rw [hm'.map_map_of_aemeasurable hm]
  calc
    _ = (criticalChaos h).map id := Measure.map_congr (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp H.2.1.1.1] with z hz
      exact hf.2.surjOn.rightInvOn_invFunOn (not_not.mp hz))
    _ = _ := Measure.map_id

end CriticalFK.P54
