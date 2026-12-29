import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Thickening

/-! Tightness from compact approximations at every spatial scale. Closed
thickenings need not be compact; their intersection is compact when the
thickening radii tend to zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal

namespace CriticalFK.P38

theorem isCompact_iInter_cthickening {X : Type*} [MetricSpace X] [CompleteSpace X]
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n)) :
    IsCompact (⋂ n, cthickening (u n) (K n)) := by
  apply TotallyBounded.isCompact_of_isClosed
  · apply Metric.totallyBounded_iff.2
    intro δ hδ
    obtain ⟨n, hn⟩ := (hu.eventually_lt_const (by positivity : 0 < δ / 2)).exists
    obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 (hK n).totallyBounded
      (δ / 2) (by positivity)
    refine ⟨t, ht, ?_⟩
    intro x hx
    have hx' := cthickening_subset_thickening' (by positivity : 0 < δ / 2) hn
      (K n) (mem_iInter.1 hx n)
    obtain ⟨z, hz, hdxz⟩ := mem_thickening_iff.1 hx'
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hcover hz)
    obtain ⟨hyt, hzy⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨hyt, ?_⟩⟩
    have hdzy : dist z y < δ / 2 := hzy
    change dist x y < δ
    linarith [dist_triangle x z y]
  · exact isClosed_iInter fun _ => isClosed_cthickening

theorem isTightMeasureSet_of_compact_thickenings {X : Type*}
    [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    {S : Set (Measure X)}
    (h : ∀ δ > (0 : ℝ), ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ (cthickening δ K)ᶜ ≤ ε) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨v, hv, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  obtain ⟨u, _, hu, ht⟩ : ∃ u : ℕ → ℝ,
      StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto (0 : ℝ)
  choose K hK hm using fun n => h (u n) (hu n) (v n) (hv n)
  refine ⟨⋂ n, cthickening (u n) (K n), isCompact_iInter_cthickening ht K hK, ?_⟩
  intro μ hμ
  calc
    μ (⋂ n, cthickening (u n) (K n))ᶜ =
        μ (⋃ n, (cthickening (u n) (K n))ᶜ) := by rw [compl_iInter]
    _ ≤ ∑' n, μ (cthickening (u n) (K n))ᶜ := measure_iUnion_le _
    _ ≤ ∑' n, v n := ENNReal.tsum_le_tsum fun n => hm n μ hμ
    _ ≤ ε := hsum.le

#print axioms isTightMeasureSet_of_compact_thickenings

end CriticalFK.P38
