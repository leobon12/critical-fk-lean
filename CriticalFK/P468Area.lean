import CriticalFK.P87Critical
import CriticalFK.P53Chart

/-! P468: critical area covariance for every conformal chart of one good field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open S01 P87

variable {U V : Window} {h : Fld U} {f : ℂ → ℂ}

theorem chg_two_charged (hf : Conf f V U) :
    chg 2 V f h = S04.chargedField (V := V) 2 f (fun _ => 0) h := by
  unfold MoT.chg S04.chargedField
  congr 1
  funext z
  norm_num [MoT.corr, MoT.Q, QuantumZipper.Qc]

theorem critical_sequence_chg (H : P47.CriticalGood h) (hf : Conf f V U) :
    ChaosSequenceLimit chaosSubsequence (chg 2 V f h)
      (P87.pull (points V) f (S04.sourceInverse V f) (criticalChaos h)) := by
  have hi := P87.source_inj hf
  have hv := hi.vg ((P47.chaosSequenceLimit_iff_vague _ _ _).1 H.1)
  have hw := P87.vague_weight V.isOpen
    (fun n => P87.pull_off V.isOpen (normalizedChaos (nearParameter (chaosSubsequence n)) h))
    (fun n K hK hKV => hi.pull_finite
      (P47.normalizedChaos_local (P47.nearParameter_mem _).2 h).2 hK hKV)
    hv (P87.residual_tendsto (P47.nearParameter_tendsto.comp
      P47.chaosSubsequence_strictMono.tendsto_atTop)) (P87.conf_log_cont hf)
  apply (P47.chaosSequenceLimit_iff_vague _ _ _).2
  have e : ∀ n, normalizedChaos (nearParameter (chaosSubsequence n)) (chg 2 V f h) =
      (P87.pull (points V) f (S04.sourceInverse V f)
        (normalizedChaos (nearParameter (chaosSubsequence n)) h)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (nearParameter (chaosSubsequence n) *
          (2 - MoT.Q (nearParameter (chaosSubsequence n))) * Real.log ‖deriv f z‖))) := by
    intro n
    rw [chg_two_charged hf]
    exact P87.bulk_step (P47.nearParameter_mem _) (H.2.2 n) hf hi.left _
  simpa only [e, Function.comp_def, points] using hw

theorem critical_area_chg (H : P47.CriticalGood h) (hf : Conf f V U) :
    criticalChaos (chg 2 V f h) =
      P87.pull (points V) f (S04.sourceInverse V f) (criticalChaos h) :=
  P47.criticalChaos_eq (critical_sequence_chg H hf)

theorem critical_area_values (H : P47.CriticalGood h) (hf : Conf f V U)
    {B : Set ℂ} (hB : MeasurableSet B) (hBV : B ⊆ points V) :
    criticalChaos (chg 2 V f h) B = criticalChaos h (f '' B) := by
  rw [critical_area_chg H hf, (P87.source_inj hf).pull_apply _ hB hBV]

theorem critical_good_chg (H : P47.CriticalGood h) (hf : Conf f V U) :
    P47.CriticalGood (chg 2 V f h) := by
  have hs := critical_sequence_chg H hf
  have he := critical_area_chg H hf
  refine ⟨by rwa [he], ⟨P47.criticalChaos_local _, ?_, ?_⟩, fun n => ?_⟩
  · intro z
    by_cases hz : z ∈ points V
    · rw [critical_area_values H hf (measurableSet_singleton z) (singleton_subset_iff.2 hz), image_singleton]
      exact H.2.1.2.1 _
    · exact measure_mono_null (singleton_subset_iff.2 hz) (P47.criticalChaos_local _).1
  · intro B hB hBV hne
    rw [critical_area_values H hf hB.measurableSet hBV]
    exact H.2.1.2.2 _ (S03A4.conf_opn hf B hBV hB)
      ((image_mono hBV).trans hf.maps.image_subset) (hne.image f)
  · rw [chg_two_charged hf, P87.charged_eq hf _ 2 continuousOn_const]
    exact (S03A2M.area_add (P47.nearParameter_mem _)
      (S03A4.area_chart (P47.nearParameter_mem _) (H.2.2 n) hf).1
      ((continuousOn_const.mul (P87.conf_log_cont hf)).add continuousOn_const)).1

theorem critical_area_map (H : P47.CriticalGood h) (hf : ConfOnto f V U) :
    (criticalChaos (chg 2 V f h)).map f = criticalChaos h :=
  P53.map_eq_of_conf_values hf (P47.criticalChaos_local _).1
    (P47.criticalChaos_local _).1 (fun B hBV hB => critical_area_values H hf.conf hB hBV)

#print axioms critical_good_chg
#print axioms critical_area_map
end CriticalFK.P468
