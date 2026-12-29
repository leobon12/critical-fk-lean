import CriticalFK.P704Near

/-! P1828: a variable with values in a metric space is readable by the bare maps if Borel functions of the bare maps converge to it
along a further subsequence of every subsequence (`read_limit`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1828
open I01 P704

variable {Ω : Type} [MeasurableSpace Ω]

theorem in_measure {E : Type} [PseudoMetricSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {R : ℕ → Ω → E} {V : Ω → E}
    (hR : ∀ j, AEStronglyMeasurable (R j) μ)
    (h : ∀ ns : ℕ → ℕ, StrictMono ns → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun j => R (ns (φ j)) ω) atTop (𝓝 (V ω))) : TendstoInMeasure μ R atTop V := by
  intro ε hε
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨c, -, hnc⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, -, h1⟩ := h _ hnc
  exact ⟨c ∘ φ, tendstoInMeasure_of_tendsto_ae (fun j => hR (ns (c (φ j)))) h1 ε hε⟩

theorem read_limit {x : RawSurfaceData Ω} [IsProbabilityMeasure x.primary.law] {E : Type} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {V : Ω → E}
    (hV : Measurable V) (hb : ∀ j, Measurable (bare x j)) {r : ℕ → Bare → E} (hr : ∀ j, Measurable (r j))
    (h : ∀ ns : ℕ → ℕ, StrictMono ns → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => r (ns (φ j)) (bare x (ns (φ j)) ω)) atTop (𝓝 (V ω))) :
    Measurable[readSpace x] V := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have hm := in_measure (R := fun j ω => r j (bare x j ω)) (fun j => ((hr j).comp (hb j)).aestronglyMeasurable) h
  refine @measurable_of_isClosed E Ω _ _ _ (readSpace x) V fun K hK => ⟨(hV hK.measurableSet).nullMeasurableSet, fun ε hε => ?_⟩
  have hε2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  -- a thin shell around K
  obtain ⟨d, hd, hshell⟩ : ∃ d > 0, x.primary.law (V ⁻¹' (Metric.thickening (2 * d) K \ K)) < ENNReal.ofReal (ε / 2) := by
    have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := x.primary.law) (A := (∅ : Set Ω)) atTop .empty
      (As := fun n : ℕ => V ⁻¹' (Metric.thickening (2 * (1 / ((n : ℝ) + 1))) K \ K))
      (fun n => hV (Metric.isOpen_thickening.measurableSet.diff hK.measurableSet)) (Eventually.of_forall fun ω => by
        by_cases hω : V ω ∈ K
        · exact Eventually.of_forall fun n => iff_of_false (fun h2 => h2.2 hω) (notMem_empty _)
        · have h2 : V ω ∉ closure K := by rwa [hK.closure_eq]
          rw [Metric.closure_eq_iInter_thickening] at h2
          simp only [mem_iInter, not_forall] at h2
          obtain ⟨s, hs, h3⟩ := h2
          have h4 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
          filter_upwards [h4.eventually (gt_mem_nhds hs)] with n hn
          exact iff_of_false (fun h5 => h3 (Metric.thickening_mono hn.le _ h5.1)) (notMem_empty _))
    rw [measure_empty] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε2)).exists
    exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩
  filter_upwards [(hm (ENNReal.ofReal d) (ENNReal.ofReal_pos.2 hd)).eventually (gt_mem_nhds hε2)] with j hj
  refine ⟨r j ⁻¹' Metric.thickening d K, hr j Metric.isOpen_thickening.measurableSet, ?_⟩
  have hsub : symmDiff (V ⁻¹' K) (bare x j ⁻¹' (r j ⁻¹' Metric.thickening d K)) ⊆
      {ω | ENNReal.ofReal d ≤ edist (r j (bare x j ω)) (V ω)} ∪ V ⁻¹' (Metric.thickening (2 * d) K \ K) := by
    intro ω hω
    by_cases hn : ENNReal.ofReal d ≤ edist (r j (bare x j ω)) (V ω)
    · exact Or.inl hn
    have hn' : dist (r j (bare x j ω)) (V ω) < d := by
      rw [not_le, edist_dist] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff hd).1 hn
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (h2 (Metric.mem_thickening_iff.2 ⟨V ω, h1, hn'⟩)).elim
    · obtain ⟨y, hy, h3⟩ := Metric.mem_thickening_iff.1 h1
      refine Or.inr ⟨Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩, h2⟩
      linarith [dist_triangle_left (V ω) y (r j (bare x j ω))]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hj.le hshell.le).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end CriticalFK.P1828
#print axioms CriticalFK.P1828.read_limit
