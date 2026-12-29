import CriticalFK.F13Deterministic

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- The extended definition is finite on the intended domain, also at zero mass. -/
theorem ghpEDist_lt_top {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ghpEDist μ ν < ⊤ := by
  letI : MetricSpace (X ⊕ Y) := metricSpaceSum
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  let a : Ambient X Y := ⟨metricSpaceSum, isometry_inl, isometry_inr⟩
  apply lt_of_le_of_lt (iInf_le_of_le a le_rfl)
  apply max_lt
  · exact (hausdorffEDist_ne_top_of_nonempty_of_bounded
      (range_nonempty _) (range_nonempty _)
      (isCompact_range isometry_inl.continuous).isBounded
      (isCompact_range isometry_inr.continuous).isBounded).lt_top
  · exact levyProkhorovEDist_lt_top _ _

/-- Convergence of the extended and real distances is equivalent on compact
finite-measure spaces; the value at infinity of `toReal` causes no problem. -/
theorem ghp_real_convergence_iff {X : ℕ → Type*} {Y : Type*}
    [∀ n, MetricSpace (X n)] [MetricSpace Y]
    [∀ n, CompactSpace (X n)] [CompactSpace Y]
    [∀ n, Nonempty (X n)] [Nonempty Y]
    [∀ n, MeasurableSpace (X n)] [MeasurableSpace Y]
    [∀ n, BorelSpace (X n)] [BorelSpace Y]
    (μn : ∀ n, Measure (X n)) (ν : Measure Y)
    [∀ n, IsFiniteMeasure (μn n)] [IsFiniteMeasure ν] :
    Tendsto (fun n => ghpDist (μn n) ν) atTop (𝓝 0) ↔
      Tendsto (fun n => ghpEDist (μn n) ν) atTop (𝓝 0) := by
  constructor
  · intro h
    have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, ghpDist, ENNReal.ofReal_zero,
      ENNReal.ofReal_toReal (ghpEDist_lt_top _ _).ne] using h'
  · intro h
    have h' := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h
    simpa only [Function.comp_def, ENNReal.toReal_zero, ghpDist] using h'

/-- Forgetting the measure can only decrease distance. -/
theorem gh_le_ghp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    ENNReal.ofReal (GromovHausdorff.ghDist X Y) ≤ ghpEDist μ ν := by
  apply le_iInf
  intro a
  letI : MetricSpace (X ⊕ Y) := a.metric
  have h := GromovHausdorff.ghDist_le_hausdorffDist a.left a.right
  exact (ENNReal.ofReal_le_ofReal h).trans
    (ENNReal.ofReal_toReal_le.trans (le_max_left _ _))

/-- Zero GHP distance already forces an isometry of the entire carriers.
The additional requirement that the isometry preserve the measures is essential. -/
theorem isometry_of_ghpEDist_zero {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (h : ghpEDist μ ν = 0) : Nonempty (X ≃ᵢ Y) := by
  have hg := gh_le_ghp μ ν
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hg
  have hzero : GromovHausdorff.ghDist X Y = 0 := le_antisymm hg dist_nonneg
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (dist_eq_zero.mp hzero)

end CriticalFK.F13
