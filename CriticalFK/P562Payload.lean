import CriticalFK.P562Records
import CriticalFK.P562Truncation
import CriticalFK.P562TapeRepair

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P562
open I01

attribute [local irreducible] blockPayload blockParameter blockPayloadMeasurable
  blockReadoutMeasurable primaryInputMeasurable primaryNodeMeasurable

/-- The complete record after the unused-rank correction. -/
def actualRecordLawRepaired {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (c : FiniteChartCode) (bound j : ℕ) : Measure (ChartRecord c) :=
  (finiteChartMeasure p c bound j).map fun z => recordOf c (p.scale j) (F j c)
    (finiteKey p c j z, fun b => actualBlockSeedsRepaired c b (p.finite j z.1) (p.scale j) z.2)

/-- Same density localization, with the repaired actual record at finite size. -/
def chartComparisonRepaired {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (c : FiniteChartCode) (bound : ℕ) (N : CompletionLimits c) :
    S13.DensityComparison (ChartRecord c) ChartScales (ℕ → ℝ) :=
  { chartComparison p F c bound N with
    actual := actualRecordLawRepaired p F c bound
    cutoff := fun m j e => min 1 ((m + 1) /
      (actualRecordLawRepaired p F c bound j).rnDeriv (completedRecordLaw c (p.scale j) (F j c)) e)
    weight := fun m j e => (min
      ((actualRecordLawRepaired p F c bound j).rnDeriv (completedRecordLaw c (p.scale j) (F j c)) e)
        (m + 1)).toReal }

/-- The limit fields play no role in this finite-size density assertion. -/
def U7_4_density_actual_repaired : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    S13.U7_4_density (chartComparisonRepaired p F c bound N)

/-- All non-combinatorial parts of the original payload target. -/
theorem density_of_ac (hB : BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω) (h : IsBlockExtraction p F L) (c : FiniteChartCode)
    (hc : c.Separable) (bound : ℕ) (N : CompletionLimits c)
    (hP : ∀ j, 1 < p.scale j)
    (ha : ∀ j, actualRecordLaw p F c bound j ≪ completedRecordLaw c (p.scale j) (F j c)) :
    S13.U7_4_density (chartComparison p F c bound N) := by
  have hr j := completedRecordLaw_probability hB c hc (p.scale j) (hP j) (F j c)
    (h.2.1.1 j c)
  have hf j : IsFiniteMeasure (actualRecordLaw p F c bound j) := by
    haveI := (h.2.2.2.2.2 c bound).2.2.1 j
    exact Measure.isFiniteMeasure_map _ _
  refine ⟨hr,hf,fun m j => ?_⟩
  haveI := hr j
  haveI := hf j
  exact truncated_density _ _ (ha j) m

/-- The same assembly applies verbatim to the repaired complete record. -/
theorem density_repaired_of_ac (hB : BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω) (h : IsBlockExtraction p F L) (c : FiniteChartCode)
    (hc : c.Separable) (bound : ℕ) (N : CompletionLimits c)
    (hP : ∀ j, 1 < p.scale j)
    (ha : ∀ j, actualRecordLawRepaired p F c bound j ≪ completedRecordLaw c (p.scale j) (F j c)) :
    S13.U7_4_density (chartComparisonRepaired p F c bound N) := by
  have hr j := completedRecordLaw_probability hB c hc (p.scale j) (hP j) (F j c)
    (h.2.1.1 j c)
  have hf j : IsFiniteMeasure (actualRecordLawRepaired p F c bound j) := by
    haveI := (h.2.2.2.2.2 c bound).2.2.1 j
    exact Measure.isFiniteMeasure_map _ _
  refine ⟨hr,hf,fun m j => ?_⟩
  haveI := hr j
  haveI := hf j
  exact truncated_density _ _ (ha j) m

end CriticalFK.P562
