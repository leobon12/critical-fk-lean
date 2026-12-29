import CriticalFK.I01DefsCommon

/-! A further deterministic subsequence keeps the spatial comparison and the
already convergent numerical arrays, with their newly defined liminf readers. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem finiteWeakly_subsequence {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (h : S09.FiniteWeakly μ ν)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) : S09.FiniteWeakly (μ ∘ r) ν :=
  ⟨fun j => h.1 (r j), h.2.1, fun f hc hb => (h.2.2 f hc hb).comp hr⟩

theorem fullLoops_subsequence {x : ℕ → S09.FiniteSample} {y : S09.SphereSample}
    {H : ∀ j, S09.Source (x j) ≃ₜ ST3.Sphere}
    (h : S09.FullLoopComparison x y H) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    S09.FullLoopComparison (x ∘ r) y (fun j => H (r j)) := by
  obtain ⟨η, hη, hlim⟩ := h
  exact ⟨fun j => η (r j), fun j => hη (r j), fun ε hε => hr.eventually (hlim ε hε)⟩

theorem spatial_subsequence (x : SpatialData Ω) (h : IsSpatialExtraction x)
    (r : ℕ → ℕ) (hr : StrictMono r) : IsSpatialExtraction (x.restrict r) := by
  refine ⟨h.1.comp hr, h.2.1, fun j => h.2.2.1 (r j), h.2.2.2.1,
    h.2.2.2.2.1, ?_⟩
  filter_upwards [h.2.2.2.2.2] with ω hω
  exact ⟨fun j => hω.1 (r j),
    fun ε hε => hr.tendsto_atTop.eventually (hω.2.1 ε hε),
    finiteWeakly_subsequence hω.2.2.1 hr.tendsto_atTop,
    fullLoops_subsequence hω.2.2.2.1 hr.tendsto_atTop,
    fun i => (hω.2.2.2.2 i).comp hr.tendsto_atTop⟩

theorem tendsto_liminf_subsequence {u : ℕ → ℝ≥0∞}
    (h : Tendsto u atTop (𝓝 (liminf u atTop)))
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Tendsto (u ∘ r) atTop (𝓝 (liminf (u ∘ r) atTop)) := by
  have ht := h.comp hr
  rw [ht.liminf_eq]
  exact ht

theorem observations_subsequence (x : SpatialData Ω) (T : ℕ → ℝ)
    (h : HasObservationLimits x T) (r : ℕ → ℕ) (hr : StrictMono r) :
    HasObservationLimits (x.restrict r) T := by
  refine ⟨fun j q k => h.1 (r j) q k, ?_⟩
  filter_upwards [h.2] with ω hω
  intro q k
  exact tendsto_liminf_subsequence (hω q k) hr.tendsto_atTop

theorem variational_subsequence (x : SpatialData Ω) (T : ℕ → ℝ)
    (h : HasVariationalLimits x T) (r : ℕ → ℕ) (hr : StrictMono r) :
    HasVariationalLimits (x.restrict r) T := by
  refine ⟨fun j q k => h.1 (r j) q k, fun j q k => h.2.1 (r j) q k, ?_⟩
  filter_upwards [h.2.2] with ω hω
  intro q k
  exact ⟨tendsto_liminf_subsequence (hω q k).1 hr.tendsto_atTop,
    tendsto_liminf_subsequence (hω q k).2 hr.tendsto_atTop⟩

end CriticalFK.P534
