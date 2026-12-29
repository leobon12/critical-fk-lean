import CriticalFK.I01DefsRetention
import Mathlib.Topology.Sequences

/-! Compactness turns the installed two-sided Cauchy estimate into convergence
to the upper limit. Empty cells are allowed throughout. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P538

def SetsCauchy (A : ℕ → Set ST1.Sphere) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ j ≥ N, ∀ k ≥ N,
    (∀ x ∈ A j, ∃ y ∈ A k, dist x y < ε) ∧
    (∀ y ∈ A k, ∃ x ∈ A j, dist x y < ε)

theorem spatialSetLimit_of_cauchy {A : ℕ → Set ST1.Sphere}
    (h : SetsCauchy A) : I01.SpatialSetLimit A (I01.spatialUpperLimit A) := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := h (ε / 3) he
  filter_upwards [eventually_ge_atTop N] with j hj
  constructor
  · intro x hx
    have hz : ∀ n, ∃ z ∈ A (max N n), dist x z < ε / 3 :=
      fun n => (hN j hj (max N n) (le_max_left _ _)).1 x hx
    choose z hz hd using hz
    obtain ⟨y, r, hr, hy⟩ := CompactSpace.tendsto_subseq z
    refine ⟨y, ?_, ?_⟩
    · apply mem_iInter.mpr
      intro k
      apply isClosed_closure.mem_of_tendsto hy
      filter_upwards [hr.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
      apply subset_closure
      exact mem_iUnion₂.mpr ⟨max N (r n), le_trans hn (le_max_right _ _), hz (r n)⟩
    · have hdist : Tendsto (fun n => dist x (z (r n))) atTop (𝓝 (dist x y)) :=
        tendsto_const_nhds.dist hy
      have hh : dist x y ≤ ε / 3 := le_of_tendsto hdist
        (Eventually.of_forall fun n => (hd (r n)).le)
      linarith
  · intro y hy
    have hc : y ∈ closure (⋃ k ≥ N, A k) := mem_iInter.mp hy N
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hc (ε / 3) he
    obtain ⟨k, hk, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨w, hw, hzw⟩ := (hN k hk j hj).1 z hz
    exact ⟨w, hw, by rw [dist_comm]; linarith [dist_triangle y z w]⟩

theorem retainedCell_limits {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (hp : I01.IsPrimaryExtraction p) :
    ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂I01.mosaicMarkLaw,
      I01.eventuallyAdmissible p ω h m → ∀ i < (I01.mosaicRequests h).length,
        I01.SpatialSetLimit (fun j => I01.retainedCell p j ω h m i)
          (I01.spatialUpperLimit (fun j => I01.retainedCell p j ω h m i)) := by
  have hC : I01.PrimaryObservationCauchy p :=
    hp.2.2.2.2.2.2.2.2.2.2.2
  intro h
  filter_upwards [hC h] with ω hω
  filter_upwards [hω] with m hm
  intro ha i hi
  apply spatialSetLimit_of_cauchy
  apply hm _ i hi
  filter_upwards [ha] with j hj
  exact hj.2.1

end CriticalFK.P538
