import CriticalFK.P60Plain
import CriticalFK.P60Graphs
import CriticalFK.ST4Named

noncomputable section
open MeasureTheory Set Topology
open scoped Classical ENNReal NNReal

namespace CriticalFK.P60

theorem CommonLocalVersions_of (h : S02.L2_10) : ST4.CommonLocalVersions :=
  dgLocalAll_of h

theorem criticalLaw_from_readings (h6 : S01.P2_6) (h9 : S01.P2_9)
    (hi : S02.U2_6_metric_input) (hm : S02.P2_16)
    (hc : ST4.CriticalReadingsPcrit) (hs : ST4.SubcriticalCircleReadings) :
    ST4.CriticalLawIsPcrit := by
  have hp : ST4.SphereSpecification ST2.Pcrit :=
    ⟨(T1_1_plain_of h6 h9 hi hm).1, hc, hs⟩
  have hl : ST4.SphereSpecification ST4.criticalLaw :=
    Classical.epsilon_spec ⟨ST2.Pcrit, hp⟩
  have he := (T1_1_plain_of h6 h9 hi hm).2 ST4.criticalLaw hl.1
  exact ⟨hl, he, fun P hP => ((T1_1_plain_of h6 h9 hi hm).2 P hP.1).trans he.symm⟩

theorem targetValue_measurable {M : ST2.HMinusOne → ST2.SphereDistance}
    (hM : Measurable M) : ST4.TargetMeasurable M := by
  apply Measurable.prodMk _ measurable_const
  apply (ST3.jointState_measurable_iff _ _ _).2
  have hf : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable
  have ha : Measurable (fun s : ST2.State => s.2) := continuous_snd.measurable
  exact ⟨ha.comp measurable_fst,
    FullGraphMeasurable_of.comp (hM.comp (hf.comp measurable_fst)),
    measurable_snd⟩

theorem completion_nonneg {d : ST2.SphereDistance} (hd : ST2.CompletionAddsMarks d) :
    ∀ x y, 0 ≤ d (x, y) := by
  obtain ⟨m, _, hm, _⟩ := hd
  intro x y
  rw [← hm x y]
  exact @dist_nonneg _ m.toPseudoMetricSpace x y

theorem targets_from_law (h : ST4.CriticalLawIsPcrit) (hm : S02.P2_16) :
    ST4.TargetAll := by
  intro ξ D hD
  have he : ∃ M, ST2.CompletedMetricRealization ST4.criticalLaw D M := by
    rw [h.2.1]
    exact ⟨ST2.criticalMetric D, hm.1 ξ D hD⟩
  have hM : ST2.CompletedMetricRealization ST4.criticalLaw D (ST4.criticalMetric D) :=
    Classical.epsilon_spec he
  refine ⟨hM, targetValue_measurable hM.measurable_metric, ?_⟩
  exact hM.completion.mono fun _ hd => completion_nonneg hd

theorem italic_from_readings (h6 : S01.P2_6) (h9 : S01.P2_9)
    (hi : S02.U2_6_metric_input) (hm : S02.P2_16) (hl : S02.L2_10)
    (hc : ST4.CriticalReadingsPcrit) (hs : ST4.SubcriticalCircleReadings) :
    ST4.T1_1_italic := by
  have h := criticalLaw_from_readings h6 h9 hi hm hc hs
  refine ⟨h.1, h.2.2, ?_, hi.1, CommonLocalVersions_of hl,
    targets_from_law h hm, FullGraphExists_of, FullGraphMeasurable_of⟩
  exact Classical.epsilon_spec h.1.1.area

end CriticalFK.P60
