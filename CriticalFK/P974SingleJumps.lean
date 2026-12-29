import CriticalFK.P930Clock
import CriticalFK.P474ListRecovery
import CriticalFK.P149CornerLaw

/-! Absence of simultaneous side jumps under arbitrary split mixtures.
The uncountable-time event is universally null measurable by projection. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P974
open S07 P474 P930

/-- Project the jointly measurable event of two nonzero jumps at one time. -/
theorem singleJumps_nullMeasurable (μ : Measure CornerPath) [SFinite μ] :
    NullMeasurableSet {v | SingleJumps v} μ := by
  have hn : NullMeasurableSet
      {v : CornerPath | ∃ t, sideJump v .left t ≠ 0 ∧ sideJump v .right t ≠ 0} μ := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ
      (E := {p : CornerPath × ℝ≥0 |
        sideJump p.1 .left p.2 ≠ 0 ∧ sideJump p.1 .right p.2 ≠ 0})
    exact (measurableSet_eq_fun (P145.measurable_sideJump_joint .left)
      measurable_const).compl.inter
      (measurableSet_eq_fun (P145.measurable_sideJump_joint .right)
        measurable_const).compl
  have he : {v : CornerPath | SingleJumps v} =
      {v : CornerPath | ∃ t, sideJump v .left t ≠ 0 ∧ sideJump v .right t ≠ 0}ᶜ := by
    ext v
    simp only [mem_setOf_eq, mem_compl_iff, SingleJumps, not_exists, not_and_or, not_not]
  rw [he]
  exact hn.compl

/-- The corner regularity theorem includes all times, including lifetime. -/
theorem cornerLaw_singleJumps {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂cornerLaw z, SingleJumps v :=
  ((P149.L5_1_of.2 z hz).2.1).mono fun _ hv => hv.2.2.2.2.2.2

/-- Use the path law only after establishing a.e. measurability of its readout. -/
theorem cutMix_singleJumps (h : S44.P5_3)
    {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    ∀ᵐ p ∂S44.cutMix ρ, SingleJumps (branchPath (cutReadout 2 p)) := by
  have := cutMix_prob hρ
  have hf := cutMix_branchPath_aemeasurable h hρ
  have hl := cutMix_path_law h hρ
  have : IsProbabilityMeasure (ρ.bind cornerLaw) := by
    rw [← hl]
    exact (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have H : ∀ᵐ v ∂ρ.bind cornerLaw, SingleJumps v := by
    apply ae_bind_of_nullMeasurable (P165.measurable_cornerLaw P149.L5_1_of)
      (singleJumps_nullMeasurable _)
    exact hρ.2.mono fun _ hz => cornerLaw_singleJumps hz
  rw [← hl] at H
  exact ae_of_ae_map hf H

end CriticalFK.P974
