import CriticalFK.F13CrossLimit
import CriticalFK.F13Finite
import CriticalFK.F13Spaces

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal BoundedContinuousFunction

namespace CriticalFK.F13

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem measure_eq_of_prokhorov_zero (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : levyProkhorovEDist μ ν = 0) : μ = ν := by
  have he (s : Set Y) (hs : IsClosed s) : μ s = ν s :=
    measure_eq_measure_of_levyProkhorovEDist_eq_zero_of_isClosed h hs
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ ⟨1, zero_lt_one, measure_ne_top _ _⟩
  apply ext_of_generate_finite _ _ isPiSystem_isClosed he (he univ isClosed_univ)
  exact (BorelSpace.measurable_eq (α := Y)).trans borel_eq_generateFrom_isClosed

/-- Uniform convergence of the cross distances transfers the ambient
Prokhorov estimates to the limiting isometry. -/
theorem map_eq_of_cross_limit (a : ℕ → Ambient X Y) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, (a n).cost μ ν < ENNReal.ofReal (r n))
    (F : (X × Y) →ᵇ ℝ) (hF : Tendsto (fun n => (a n).crossBCF) atTop (𝓝 F))
    (f : X ≃ᵢ Y) (hf : ∀ x, F (x, f x) = 0) : μ.map f = ν := by
  have hb (n : ℕ) : levyProkhorovEDist (μ.map f) ν ≤
      ENNReal.ofReal (dist (a n).crossBCF F) + ENNReal.ofReal (r n) := by
    let b := a n
    letI := b.metric
    letI : TopologicalSpace (X ⊕ Y) := b.metric.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    have hmove (x : X) : dist (Sum.inr (f x)) (Sum.inl x) ≤ dist b.crossBCF F := by
      have h := BoundedContinuousFunction.dist_coe_le_dist (f := b.crossBCF) (g := F) (x, f x)
      rw [hf, Real.dist_eq, sub_zero] at h
      change |b.cross (x, f x)| ≤ dist b.crossBCF F at h
      rw [abs_of_nonneg (b.cross_nonneg _)] at h
      simpa only [Ambient.cross, dist_comm] using h
    have hm := prokhorov_map_dist_le μ (b.right.comp f.isometry).continuous.measurable
      b.left.continuous.measurable hmove
    have hp : levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr) ≤ ENNReal.ofReal (r n) :=
      (le_max_right _ _).trans (ha n).le
    rw [← prokhorov_map_isometry b.right (μ.map f) ν,
      Measure.map_map b.right.continuous.measurable f.continuous.measurable]
    exact (levyProkhorovEDist_triangle _ (μ.map Sum.inl) _).trans (add_le_add hm hp)
  have ht : Tendsto (fun n => ENNReal.ofReal (dist (a n).crossBCF F) + ENNReal.ofReal (r n))
      atTop (𝓝 0) := by
    have h₁ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iff_dist_tendsto_zero.mp hF)
    have h₂ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_add] using h₁.add h₂
  exact measure_eq_of_prokhorov_zero _ _ (le_antisymm
    (ge_of_tendsto ht (Eventually.of_forall hb)) bot_le)

/-- Separation for compact finite metric-measure spaces, without a
full-support or positive-total-mass assumption. -/
theorem measureIsometry_of_ghpDist_zero_core (X Y : CompactMM)
    (h : ghpDist X.measure Y.measure = 0) : MeasureIsometry X Y := by
  have he : ghpEDist X.measure Y.measure = 0 := by
    simpa [ghpDist, ENNReal.toReal_eq_zero_iff, (ghpEDist_lt_top X.measure Y.measure).ne] using h
  obtain ⟨r, _, hrange, hr⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have hex (n : ℕ) : ∃ a : Ambient X Y, a.cost X.measure Y.measure < ENNReal.ofReal (r n) := by
    apply iInf_lt_iff.mp
    change ghpEDist X.measure Y.measure < ENNReal.ofReal (r n)
    rw [he]
    exact ENNReal.ofReal_pos.mpr (hrange n).1
  choose a ha using hex
  have hb (n : ℕ) : (a n).cost X.measure Y.measure < 1 := by
    apply (ha n).trans
    simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (hrange n).2
  obtain ⟨F, φ, hφ, hF⟩ := cross_compactness a X.measure Y.measure hb
  have hr' := hr.comp hφ.tendsto_atTop
  obtain ⟨f, hf⟩ := isometry_of_cross_limit (fun n => a (φ n)) X.measure Y.measure
    (r ∘ φ) hr' (fun n => ha (φ n)) F hF
  exact ⟨f, map_eq_of_cross_limit (fun n => a (φ n)) X.measure Y.measure
    (r ∘ φ) hr' (fun n => ha (φ n)) F hF f hf⟩

end CriticalFK.F13
