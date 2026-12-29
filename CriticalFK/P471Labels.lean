import CriticalFK.P471SequenceClock
import CriticalFK.P471AlmostLaw

/-! Deterministic good labels approaching a prescribed label from the right. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471

theorem labels_near {R : ℝ → Prop}
    (hR : ∀ᵐ v ∂volume.restrict (Ioo (0 : ℝ) 1), R v)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ v : ℕ → ℝ, (∀ n, u < v n ∧ v n < 1 ∧ R (v n)) ∧
      Tendsto v atTop (𝓝 u) := by
  have near : ∀ ε : ℝ, 0 < ε → ∃ v, u < v ∧ v < min 1 (u + ε) ∧ R v := by
    intro ε hε
    have hb : u < min 1 (u + ε) := lt_min hu.2 (lt_add_of_pos_right _ hε)
    have hs : Ioo u (min 1 (u + ε)) ⊆ Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨hu.1.trans hx.1, hx.2.trans_le (min_le_left _ _)⟩
    obtain ⟨v, hv, hr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (μ := (volume : Measure ℝ)) (s := Ioo u (min 1 (u + ε)))
      (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne')
      (ae_mono (Measure.restrict_mono hs le_rfl) hR)
    exact ⟨v, hv.1, hv.2, hr⟩
  choose v hv using fun n : ℕ => near (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨v, fun n => ⟨(hv n).1, (hv n).2.1.trans_le (min_le_left _ _), (hv n).2.2⟩,
    tendsto_iff_dist_tendsto_zero.2 ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hv n).1)]
  have := (hv n).2.1.trans_le (min_le_right _ _)
  linarith

theorem forSplits_sequence {R : ℝ × ℝ → Prop} (hR : S44.ForSplits R)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ v : ℕ → ℝ, S44.LabelSequence (Measure.dirac (s, u, v)) ∧
      ∀ n, u < v n ∧ R (s * v n, s * (1 - v n)) := by
  obtain ⟨v, hv, hl⟩ := labels_near (hR s hs) hu
  refine ⟨v, ⟨inferInstance, ?_⟩, fun n => ⟨(hv n).1, (hv n).2.2⟩⟩
  rw [ae_dirac_eq]
  exact ⟨hs, hu.1, hu.2,
    fun n => ⟨hu.1.trans (hv n).1, (hv n).2.1, (hv n).1.ne'⟩, hl⟩

theorem fixed_sequence_clock (happroach : S44.Q17_approach)
    (htransport : S44.Q13_transport) {s u : ℝ} {v : ℕ → ℝ}
    (hv : S44.LabelSequence (Measure.dirac (s, u, v))) (c : ℝ) :
    ∀ᵐ w ∂(S05.K 2 s).prod (S44.levelLaw c),
      clockPrefixEvent c ((s, u, v), w) := by
  have h := sequenceLaw_clock happroach htransport hv c
  have e : S44.sequenceLaw (Measure.dirac (s, u, v)) c =
      ((S05.K 2 s).prod (S44.levelLaw c)).map (Prod.mk (s, u, v)) := by
    let κ := sequenceDiskKernel.prod (Kernel.const LabelData (S44.levelLaw c))
    have : IsProbabilityMeasure (S44.levelLaw c) :=
      P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
    have he : ∀ q, κ q = (S05.K 2 q.1).prod (S44.levelLaw c) :=
      fun q => Kernel.prod_apply _ _ q
    unfold S44.sequenceLaw
    simp_rw [← he]
    simpa only [he] using Measure.dirac_bind (P91.measurable_graph κ) (s, u, v)
  rw [e] at h
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable h

#print axioms forSplits_sequence
#print axioms fixed_sequence_clock
end CriticalFK.P471
