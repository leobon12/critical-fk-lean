import CriticalFK.P474SampleLengths
import CriticalFK.P229Match

/-! Recovery of both length coordinates from jumps, for arbitrary target lists. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem cutMix_path_law (h : S44.P5_3)
    {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    (S44.cutMix ρ).map (fun p => branchPath (cutReadout 2 p)) = ρ.bind cornerLaw := by
  have hf := cutMix_branchPath_aemeasurable h hρ
  rw [Measure.map_congr hf.ae_eq_mk]
  ext A hA
  rw [Measure.map_apply hf.measurable_mk hA]
  change (ρ.bind S44.cutLaw) _ = _
  rw [Measure.bind_apply (hf.measurable_mk hA) S44.measurable_cutLaw.aemeasurable,
    Measure.bind_apply hA (P165.measurable_cornerLaw P149.L5_1_of).aemeasurable]
  have he := Measure.ae_ae_of_ae_bind S44.measurable_cutLaw.aemeasurable hf.ae_eq_mk
  apply lintegral_congr_ae
  filter_upwards [hρ.2, he] with z hz hez
  have hl := (cuttingLaw h hz).2.1.2.1
  rw [Measure.map_congr hez] at hl
  rw [← Measure.map_apply hf.measurable_mk hA, hl]

theorem cutMix_path_recovery (h : S44.P5_3)
    {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    ∀ᵐ p ∂S44.cutMix ρ, P229.PathRecovery (branchPath (cutReadout 2 p)) := by
  have := hρ.1
  have H := P229.mix_recovery P149.L5_1_of measurable_id hρ.2
  change ∀ᵐ v ∂ρ.bind cornerLaw, P229.PathRecovery v at H
  rw [← cutMix_path_law h hρ] at H
  exact ae_of_ae_map (cutMix_branchPath_aemeasurable h hρ) H

theorem list_path_recovery (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i,
      P229.PathRecovery (branchPath
        (S44.branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2)) := by
  refine ae_all_iff.2 fun i => ?_
  have hi := hu.mono fun _ hu => hu i
  have hp : IsProbabilityMeasure (μ.map (listSplit z i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_listSplit z i).aemeasurable).2 inferInstance
  have hρ : S44.SplitLaw (μ.map (listSplit z i)) := by
    refine ⟨hp, ?_⟩
    exact (ae_map_iff (measurable_listSplit z i).aemeasurable
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).2
      (hi.mono fun _ h => listSplit_pos hz h)
  have H := cutMix_path_recovery h hρ
  rw [← listCut_law ht hz c μ i hi] at H
  exact ae_of_ae_map (measurable_listCut ht c i).aemeasurable H

end CriticalFK.P474
