import CriticalFK.P03Compactification
import CriticalFK.P03Measurable
import CriticalFK.P03Removal

noncomputable section
open Set Filter Topology UniformSpace
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem continuous_extension {Y S : Type*} [MetricSpace Y] [MetricSpace S]
    [CompactSpace S] (j : Y → S) (hj : Topology.IsEmbedding j)
    (hd : DenseRange j) (hsmall : ShrinkingDiameters j)
    (hsep : SeparatedEnds j) (hY : IsLengthSpace Y) :
    ∃! d : C(S × S, ℝ), ∀ x y : Y, d (j x, j y) = dist x y := by
  obtain ⟨⟨e, he⟩, -, -⟩ := compactification j hj hd hsmall hsep hY
  let d : C(S × S, ℝ) := ⟨fun pq => dist (e.symm pq.1) (e.symm pq.2), by fun_prop⟩
  have he' (y : Y) : e.symm (j y) = (y : Completion Y) := by
    rw [← he y, e.symm_apply_apply]
  have hd' (x y : Y) : d (j x, j y) = dist x y := by
    simp only [d, ContinuousMap.coe_mk, he', Completion.dist_eq]
  refine ⟨d, hd', ?_⟩
  intro d' hd''
  apply DFunLike.coe_injective
  apply (hd.prodMap hd).equalizer d'.continuous d.continuous
  funext xy
  exact (hd'' xy.1 xy.2).trans (hd' xy.1 xy.2).symm

theorem diameter_bound_from_loop {X : Type*} [MetricSpace X] {z : X}
    (β : Path z z) (U : Set X) (a l : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hlen : pathLength β ≤ ENNReal.ofReal l)
    (haccess : ∀ x ∈ U, ∃ u ∈ range β, dist x u ≤ a) :
    ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 2 * a + l := by
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := haccess x hx
  obtain ⟨v, hv, hyv⟩ := haccess y hy
  obtain ⟨δ, -, hδ⟩ := join_on_path β hu hv
  have huv : dist u v ≤ l := by
    have hh := (edist_le_pathLength δ).trans (hδ.trans hlen)
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hl] at hh
  have := dist_triangle4 x u v y
  rw [dist_comm v y] at this
  linarith

/-- Concrete witnesses for the repaired estimates, in the metric's own topology. -/
theorem identity_shrinkingDiameters {X : Type*} [MetricSpace X] :
    ShrinkingDiameters (id : X → X) := by
  intro p ε hε
  refine ⟨Metric.ball p (ε / 2), Metric.ball_mem_nhds p (by positivity), ?_⟩
  intro x y hx hy
  have := dist_triangle x p y
  rw [dist_comm p y] at this
  change dist x p < ε / 2 at hx
  change dist y p < ε / 2 at hy
  linarith

theorem identity_separatedEnds {X : Type*} [MetricSpace X] :
    SeparatedEnds (id : X → X) := by
  intro p q hpq
  have hd : 0 < dist p q := dist_pos.2 hpq
  refine ⟨Metric.ball p (dist p q / 4), Metric.ball_mem_nhds p (by positivity),
    Metric.ball q (dist p q / 4), Metric.ball_mem_nhds q (by positivity),
    dist p q / 2, by positivity, ?_⟩
  intro x y hx hy
  change dist x p < dist p q / 4 at hx
  change dist y q < dist p q / 4 at hy
  have := dist_triangle4 p x y q
  rw [dist_comm p x] at this
  linarith

end CriticalFK.P03
