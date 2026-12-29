import CriticalFK.P1297Outline
import CriticalFK.P1297Endpoints

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace CriticalFK.P1297
open I01

/-- All scalar completion coordinates and all original block observations.
Only the extra sweep paths are removed. In particular no reader is discarded. -/
abbrev ScalarRecord (c : FiniteChartCode) :=
  (((ℕ → ℝ) × (ℕ → ℝ)) × (ℕ → ℝ)) ×
    (Fin c.blocks → BlockParameter × BlockPayload)

def scalarRecord (c : FiniteChartCode) (e : ChartRecord c) : ScalarRecord c :=
  (((e.1.1.1, e.1.1.2.1), e.1.2), e.2)

def pathRecord (c : FiniteChartCode) (e : ChartRecord c) : ℕ → S12.SidePath :=
  e.1.1.2.2

def joinRecord (c : FiniteChartCode)
    (e : ScalarRecord c × (ℕ → S12.SidePath)) : ChartRecord c :=
  (((e.1.1.1.1, e.1.1.1.2, e.2), e.1.1.2), e.1.2)

theorem scalarRecord_continuous (c : FiniteChartCode) : Continuous (scalarRecord c) := by
  unfold scalarRecord
  fun_prop

theorem pathRecord_continuous (c : FiniteChartCode) : Continuous (pathRecord c) := by
  unfold pathRecord
  fun_prop

theorem joinRecord_continuous (c : FiniteChartCode) : Continuous (joinRecord c) := by
  unfold joinRecord
  fun_prop

theorem joinRecord_split (c : FiniteChartCode) (e : ChartRecord c) :
    joinRecord c (scalarRecord c e, pathRecord c e) = e := rfl

def scalarRecordLaw (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) : Measure (ScalarRecord c) :=
  (completedRecordLaw c P r).map (scalarRecord c)

def pathRecordLaw (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) : Measure (ℕ → S12.SidePath) :=
  (completedRecordLaw c P r).map (pathRecord c)

/-- Scalar and path compact containment suffice even though these coordinates
are dependent under the completion law. -/
theorem record_tight_of_marginals (c : FiniteChartCode) (μ : ℕ → Measure (ChartRecord c))
    (hs : IsTightMeasureSet (range (fun j => (μ j).map (scalarRecord c))))
    (hp : IsTightMeasureSet (range (fun j => (μ j).map (pathRecord c)))) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hs hp ⊢
  intro ε hε
  obtain ⟨K, hK, hsK⟩ := hs (ε / 2) (by aesop)
  obtain ⟨H, hH, hpH⟩ := hp (ε / 2) (by aesop)
  refine ⟨joinRecord c '' (K ×ˢ H), (hK.prod hH).image (joinRecord_continuous c), ?_⟩
  rintro _ ⟨j, rfl⟩
  have hsub : (joinRecord c '' (K ×ˢ H))ᶜ ⊆
      scalarRecord c ⁻¹' Kᶜ ∪ pathRecord c ⁻¹' Hᶜ := by
    intro e he
    by_contra hn
    have hs : scalarRecord c e ∈ K := by simpa using (not_or.mp hn).1
    have hp : pathRecord c e ∈ H := by simpa using (not_or.mp hn).2
    exact he ⟨(scalarRecord c e, pathRecord c e), ⟨hs, hp⟩, joinRecord_split c e⟩
  calc
    _ ≤ μ j (scalarRecord c ⁻¹' Kᶜ ∪ pathRecord c ⁻¹' Hᶜ) := measure_mono hsub
    _ ≤ μ j (scalarRecord c ⁻¹' Kᶜ) + μ j (pathRecord c ⁻¹' Hᶜ) := measure_union_le _ _
    _ = (μ j).map (scalarRecord c) Kᶜ + (μ j).map (pathRecord c) Hᶜ := by
      rw [Measure.map_apply (scalarRecord_continuous c).measurable hK.measurableSet.compl,
        Measure.map_apply (pathRecord_continuous c).measurable hH.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hsK _ (mem_range_self j)) (hpH _ (mem_range_self j))
    _ = ε := ENNReal.add_halves ε

theorem scalarRecordLaw_probability (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    IsProbabilityMeasure (scalarRecordLaw c P r) := by
  have := completedRecord_probability hB c P r hr
  exact (Measure.isProbabilityMeasure_map_iff
    (scalarRecord_continuous c).aemeasurable).2 inferInstance

theorem pathRecordLaw_probability (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    IsProbabilityMeasure (pathRecordLaw c P r) := by
  have := completedRecord_probability hB c P r hr
  exact (Measure.isProbabilityMeasure_map_iff
    (pathRecord_continuous c).aemeasurable).2 inferInstance

end CriticalFK.P1297
