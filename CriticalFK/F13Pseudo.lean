import CriticalFK.F13Triangle
import CriticalFK.F13Spaces

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

private theorem ghpEDist_symm_le (μ : Measure X) (ν : Measure Y) : ghpEDist ν μ ≤ ghpEDist μ ν := by
  apply le_iInf
  intro a
  letI := a.metric
  letI : TopologicalSpace (X ⊕ Y) := a.metric.toUniformSpace.toTopologicalSpace
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  have hh := ghpEDist_le_common ν μ a.right a.left
  rw [hausdorffEDist_comm, levyProkhorovEDist_comm] at hh
  exact hh

theorem ghpEDist_comm (μ : Measure X) (ν : Measure Y) : ghpEDist μ ν = ghpEDist ν μ :=
  le_antisymm (ghpEDist_symm_le ν μ) (ghpEDist_symm_le μ ν)

theorem ghpEDist_self (μ : Measure X) : ghpEDist μ μ = 0 := by
  apply le_antisymm _ bot_le
  simpa using ghpEDist_le_common μ μ (isometry_id : Isometry (id : X → X)) isometry_id

theorem ghpEDist_zero_of_measureIsometry {A B : CompactMM} (h : MeasureIsometry A B) :
    ghpEDist A.measure B.measure = 0 := by
  obtain ⟨f, hf⟩ := h
  have hb := ghpEDist_le_common A.measure B.measure f.isometry
    (isometry_id : Isometry (id : B → B))
  apply le_antisymm _ bot_le
  simpa [hf, f.surjective.range_eq] using hb

theorem ghpDist_comm (A B : CompactMM) : ghpDist A.measure B.measure = ghpDist B.measure A.measure := by
  exact congrArg ENNReal.toReal (ghpEDist_comm A.measure B.measure)

theorem ghpDist_self (A : CompactMM) : ghpDist A.measure A.measure = 0 := by
  simp [ghpDist, ghpEDist_self]

theorem ghpDist_triangle (A B C : CompactMM) :
    ghpDist A.measure C.measure ≤ ghpDist A.measure B.measure + ghpDist B.measure C.measure := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(ghpEDist_lt_top A.measure B.measure).ne,
      (ghpEDist_lt_top B.measure C.measure).ne⟩)
    (ghpEDist_triangle A.measure B.measure C.measure)
  simpa only [ghpDist, ENNReal.toReal_add (ghpEDist_lt_top A.measure B.measure).ne
    (ghpEDist_lt_top B.measure C.measure).ne] using h

theorem ghpDist_zero_of_measureIsometry {A B : CompactMM} (h : MeasureIsometry A B) :
    ghpDist A.measure B.measure = 0 := by
  simp [ghpDist, ghpEDist_zero_of_measureIsometry h]

theorem ghpDist_congr {A B C D : CompactMM} (h : MeasureIsometry A B)
    (k : MeasureIsometry C D) : ghpDist A.measure C.measure = ghpDist B.measure D.measure := by
  have hAB := ghpDist_zero_of_measureIsometry h
  have hBA := ghpDist_zero_of_measureIsometry (measureIsometry_symm h)
  have hCD := ghpDist_zero_of_measureIsometry k
  have hDC := ghpDist_zero_of_measureIsometry (measureIsometry_symm k)
  apply le_antisymm
  · have h₁ := ghpDist_triangle A B C
    have h₂ := ghpDist_triangle B D C
    linarith
  · have h₁ := ghpDist_triangle B A D
    have h₂ := ghpDist_triangle A C D
    linarith

end CriticalFK.F13
