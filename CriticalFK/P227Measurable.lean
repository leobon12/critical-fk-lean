import CriticalFK.S11DefsExperiment
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

noncomputable section
open Set MeasureTheory IGBlueprint
namespace CriticalFK.P227
open S11

theorem continuous_closedRetraction : Continuous closedRetraction := by
  apply Continuous.subtype_mk
  exact (Continuous.inv₀ (continuous_const.max continuous_norm) fun z =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

/-- Evaluation uses the Borel space of continuous charts, not the product
sigma-algebra of arbitrary maps. -/
theorem measurable_chart_embed :
    Measurable (fun p : QuantumChart × ℂ => p.1.embed p.2) := by
  let : CompactSpace S07.ClosedDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hchart : Measurable QuantumChart.chart :=
    (comap_measurable (fun q : QuantumChart => (q.disk, q.chart))).snd
  have heval : Measurable (fun p : C(S07.ClosedDisk, Sph) × S07.ClosedDisk =>
      p.1 p.2) := continuous_eval.measurable
  exact heval.comp ((hchart.comp measurable_fst).prodMk
    (continuous_closedRetraction.measurable.comp measurable_snd))

theorem measurable_quantum (s n : ℕ) :
    Measurable (fun b : ComparisonBase => b.quantum s n) := by
  have hb : Measurable (fun b : ComparisonBase =>
      (b.scalar, b.liouville, b.roots, b.quantum)) := comap_measurable _
  exact (measurable_pi_apply n).comp ((measurable_pi_apply s).comp hb.snd.snd.snd)

theorem measurable_sourcePoint (s n : ℕ) :
    Measurable (fun w : ComparisonSample => sourcePoint w s n) := by
  have hs : Measurable (fun w : ComparisonSample => (w.2 s n).1) :=
    ((measurable_pi_apply n).comp
      ((measurable_pi_apply s).comp measurable_snd)).fst
  exact measurable_chart_embed.comp
    (((measurable_quantum s n).comp measurable_fst).prodMk hs)

theorem measurable_targetPoint (s n j : ℕ) :
    Measurable (fun w : ComparisonSample => targetPoint w s n j) := by
  have ht : Measurable (fun w : ComparisonSample => (w.2 s n).2 j) :=
    (measurable_pi_apply j).comp (((measurable_pi_apply n).comp
      ((measurable_pi_apply s).comp measurable_snd)).snd)
  exact measurable_chart_embed.comp
    (((measurable_quantum s n).comp measurable_fst).prodMk ht)

end CriticalFK.P227
