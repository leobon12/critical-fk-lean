import CriticalFK.P03Definitions
import LQGMetric.Metric.Midpoint

noncomputable section
open Set Filter Topology UniformSpace
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem length_of_dense_isometry {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    [CompleteSpace X] (j : Y → X) (hj : Isometry j) (hd : DenseRange j)
    (hY : IsLengthSpace Y) : IsLengthSpace X := by
  apply isLengthSpace_of_hasApproxMidpoints
  intro x y ε hε
  obtain ⟨a, ha⟩ := hd.exists_dist_lt x (show 0 < ε / 8 by positivity)
  obtain ⟨b, hb⟩ := hd.exists_dist_lt y (show 0 < ε / 8 by positivity)
  obtain ⟨z, hz1, hz2⟩ := hasApproxMidpoints_of_isLengthSpace hY a b (ε / 4)
    (by positivity)
  refine ⟨j z, ?_, ?_⟩
  · have h1 := dist_triangle x (j a) (j z)
    have h2 := dist_triangle4 (j a) x y (j b)
    rw [hj.dist_eq] at h1 h2
    rw [dist_comm (j a) x] at h2
    linarith
  · have h1 := dist_triangle y (j b) (j z)
    have h2 := dist_triangle4 (j a) x y (j b)
    rw [hj.dist_eq] at h1 h2
    rw [dist_comm (j a) x] at h2
    linarith

theorem completion_length {Y : Type*} [MetricSpace Y] (hY : IsLengthSpace Y) :
    IsLengthSpace (Completion Y) :=
  length_of_dense_isometry _ Completion.coe_isometry Completion.denseRange_coe hY

theorem completion_isometry {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    [CompleteSpace X] (j : Y → X) (hj : Isometry j) (hd : DenseRange j) :
    ∃ e : Completion Y ≃ᵢ X, ∀ y : Y, e (y : Completion Y) = j y := by
  let f : Completion Y → X := Completion.extension j
  have hf : Isometry f := hj.completion_extension
  have he : ∀ y : Y, f (y : Completion Y) = j y :=
    Completion.extension_coe hj.uniformContinuous
  have hr : range j ⊆ range f := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, he y⟩
  have hs : Function.Surjective f := by
    rw [← range_eq_univ]
    exact hf.isClosedEmbedding.isClosed_range.closure_eq.symm.trans (hd.mono hr).closure_eq
  exact ⟨⟨Equiv.ofBijective f ⟨hf.injective, hs⟩, hf⟩, he⟩

end CriticalFK.P03
