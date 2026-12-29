import CriticalFK.F13Common
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal BoundedContinuousFunction

namespace CriticalFK.F13

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Cross distances viewed in the fixed product topology of the two spaces. -/
noncomputable def Ambient.cross (a : Ambient X Y) (p : X × Y) : ℝ :=
  @dist (X ⊕ Y) a.metric.toDist (Sum.inl p.1) (Sum.inr p.2)

theorem Ambient.cross_nonneg (a : Ambient X Y) (p : X × Y) : 0 ≤ a.cross p := by
  let := a.metric
  exact dist_nonneg

theorem Ambient.cross_lipschitz (a : Ambient X Y) : LipschitzWith 2 a.cross := by
  let := a.metric
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := dist_dist_dist_le (Sum.inl p.1) (Sum.inr p.2) (Sum.inl q.1) (Sum.inr q.2)
  rw [a.left.dist_eq, a.right.dist_eq] at h
  change dist (a.cross p) (a.cross q) ≤ (2 : ℝ) * dist p q
  exact h.trans (by
    rw [Prod.dist_eq]
    have h₁ := le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h₂ := le_max_right (dist p.1 q.1) (dist p.2 q.2)
    linarith)

theorem Ambient.cross_distortion (a : Ambient X Y) (p q : X × Y) :
    |dist p.1 q.1 - dist p.2 q.2| ≤ a.cross p + a.cross q := by
  let := a.metric
  have h := dist_dist_dist_le (Sum.inl p.1) (Sum.inl q.1) (Sum.inr p.2) (Sum.inr q.2)
  simpa only [Ambient.cross, a.left.dist_eq, a.right.dist_eq, Real.dist_eq] using h

variable [CompactSpace X] [CompactSpace Y]

noncomputable def Ambient.crossBCF (a : Ambient X Y) : (X × Y) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨a.cross, a.cross_lipschitz.continuous⟩

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The Hausdorff component gives short cross distances from each endpoint. -/
theorem Ambient.cross_cover_left (a : Ambient X Y) (μ : Measure X) (ν : Measure Y)
    {r : ℝ} (h : a.cost μ ν < ENNReal.ofReal r) (x : X) :
    ∃ y, a.cross (x, y) < r := by
  let := a.metric
  let : TopologicalSpace (X ⊕ Y) := a.metric.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  have hh : hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) <
      ENNReal.ofReal r := (le_max_left _ _).trans_lt h
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_edist_lt_of_hausdorffEDist_lt (x := Sum.inl x) (mem_range_self x) hh
  refine ⟨y, ?_⟩
  rw [edist_dist] at hy
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h))).mp hy

theorem Ambient.cross_cover_right (a : Ambient X Y) (μ : Measure X) (ν : Measure Y)
    {r : ℝ} (h : a.cost μ ν < ENNReal.ofReal r) (y : Y) :
    ∃ x, a.cross (x, y) < r := by
  let := a.metric
  let : TopologicalSpace (X ⊕ Y) := a.metric.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  have hh : hausdorffEDist (range (Sum.inr : Y → X ⊕ Y)) (range Sum.inl) <
      ENNReal.ofReal r := by
    rw [hausdorffEDist_comm]
    exact (le_max_left _ _).trans_lt h
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_edist_lt_of_hausdorffEDist_lt (x := Sum.inr y) (mem_range_self y) hh
  refine ⟨x, ?_⟩
  rw [edist_comm, edist_dist] at hx
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h))).mp hx

theorem Ambient.cross_bounded (a : Ambient X Y) (μ : Measure X) (ν : Measure Y)
    (h : a.cost μ ν < 1) (p : X × Y) : a.cross p ≤ 1 + diam (univ : Set Y) := by
  obtain ⟨y, hy⟩ := a.cross_cover_left μ ν (r := 1) (by simpa using h) p.1
  let := a.metric
  have hd : dist y p.2 ≤ diam (univ : Set Y) :=
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have ht := dist_triangle (Sum.inl p.1) (Sum.inr y) (Sum.inr p.2)
  rw [a.right.dist_eq] at ht
  exact ht.trans (add_le_add hy.le hd)

/-- Uniformly small ambient costs yield a uniformly convergent subsequence
of cross-distance functions. This compactness argument retains zero-mass points. -/
theorem cross_compactness (a : ℕ → Ambient X Y) (μ : Measure X) (ν : Measure Y)
    (h : ∀ n, (a n).cost μ ν < 1) :
    ∃ F : (X × Y) →ᵇ ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => (a (φ n)).crossBCF) atTop (𝓝 F) := by
  have hc : IsCompact (closure (range (fun n => (a n).crossBCF))) := by
    apply BoundedContinuousFunction.arzela_ascoli
      (Icc 0 (1 + diam (univ : Set Y))) isCompact_Icc
    · rintro f p ⟨n, rfl⟩
      exact ⟨(a n).cross_nonneg p, (a n).cross_bounded μ ν (h n) p⟩
    · apply equicontinuous_of_continuity_modulus (fun t : ℝ => 2 * t)
      · simpa using (tendsto_const_nhds.mul tendsto_id :
          Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 (2 * 0)))
      · rintro p q ⟨f, n, rfl⟩
        exact (a n).cross_lipschitz.dist_le_mul p q
  obtain ⟨F, _, φ, hφ, hF⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨F, φ, hφ, hF⟩

end CriticalFK.F13
