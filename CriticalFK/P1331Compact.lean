import CriticalFK.P1331Outline

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1331

/-- Shrinking closed balls can replace compact sets only at one fixed point.
This argument does not assume completeness of the ambient metric. -/
theorem compact_ball_inter {X : Type*} [MetricSpace X] (o : X)
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n)) :
    IsCompact (⋂ n : ℕ, Metric.closedBall o (1 / ((n : ℝ) + 1)) ∪ K n) := by
  let C := ⋂ n : ℕ, Metric.closedBall o (1 / ((n : ℝ) + 1)) ∪ K n
  have hC : IsClosed C := isClosed_iInter fun n =>
    Metric.isClosed_closedBall.union (hK n).isClosed
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f hf
  have hc : C ∈ f := le_principal_iff.mp hf
  by_cases hk : ∃ n, K n ∈ f
  · obtain ⟨n, hn⟩ := hk
    obtain ⟨x, _, hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp (hK n) f
      (le_principal_iff.mpr hn)
    exact ⟨x, hC.mem_of_tendsto (show Tendsto id (f : Filter X) (𝓝 x) from hx) hc, hx⟩
  · push Not at hk
    refine ⟨o, mem_iInter.mpr (fun n => Or.inl (Metric.mem_closedBall.mpr ?_)), ?_⟩
    · simp only [dist_self]
      positivity
    · refine Metric.nhds_basis_ball.ge_iff.mpr fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      filter_upwards [hc, Ultrafilter.compl_mem_iff_notMem.mpr (hk n)] with x hx hx'
      have hh := mem_iInter.mp hx n
      exact Metric.mem_ball.mpr ((hh.resolve_right hx').trans_lt hn)

/-- Finitely many exceptional indices can be included using singleton tightness. -/
theorem fill_finite {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (hs : ∀ j, IsTightMeasureSet {μ j})
    (S : Set X) (ε : ℝ≥0∞) (hε : 0 < ε)
    (K : Set X) (hK : IsCompact K) (h : ∀ᶠ j in atTop, μ j (S ∪ K)ᶜ ≤ ε) :
    ∃ L, IsCompact L ∧ ∀ j, μ j (S ∪ L)ᶜ ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have ht (j : ℕ) : ∃ C, IsCompact C ∧ μ j Cᶜ ≤ ε := by
    obtain ⟨C, hC, hc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (hs j) ε hε
    exact ⟨C, hC, hc _ rfl⟩
  choose C hC hc using ht
  refine ⟨K ∪ ⋃ j ∈ Finset.range N, C j,
    hK.union ((Finset.finite_toSet _).isCompact_biUnion fun j _ => hC j), ?_⟩
  intro j
  by_cases hj : j < N
  · refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hc j)
    exact (subset_biUnion_of_mem (Finset.mem_range.mpr hj)).trans
      (subset_union_right.trans subset_union_right)
  · exact (measure_mono (compl_subset_compl.mpr
      (union_subset_union_right S subset_union_left))).trans (hN j (by omega))

/-- Compact containment away from an arbitrarily small ball at a fixed point,
with arbitrarily small error, implies tightness. -/
theorem tight_of_ball_compact {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (o : X) (hs : ∀ j, IsTightMeasureSet {μ j})
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ K, IsCompact K ∧ ∀ᶠ j in atTop, μ j (Metric.closedBall o δ ∪ K)ᶜ ≤ ε) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he, heε⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  have hk (n : ℕ) : ∃ K, IsCompact K ∧
      ∀ j, μ j (Metric.closedBall o (1 / ((n : ℝ) + 1)) ∪ K)ᶜ ≤ e n := by
    obtain ⟨K, hK, hj⟩ := h (e n) (by exact_mod_cast he n)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact fill_finite μ hs _ _ (by exact_mod_cast he n) K hK hj
  choose K hK hm using hk
  refine ⟨_, compact_ball_inter o K hK, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [compl_iInter]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hm · j)).trans heε.le)

end CriticalFK.P1331
