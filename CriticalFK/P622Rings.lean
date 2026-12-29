import CriticalFK.P622Data
import CriticalFK.P613Data
import CriticalFK.P613Exterior

/-! P622: available closed representatives of the two punctured ring charts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P622
open S49 ST3

theorem old_loop_avoids_pole (v : ValidInput) : pole ∉ v.r.1.2.trace :=
  P613.pole_not_trace v.hole.sub

theorem outer_radius_zero (v : ValidInput) : v.r.rim.1 = 0 := by
  obtain ⟨a, ha, _⟩ := v.hole.outer
  exact norm_eq_zero.mp
    (P613.inverse_edge_sphere v.hole.simple (old_loop_avoids_pole v) v.hole.around ha).1

/-- The inner chart can already be chosen continuously and injectively on the
closed disk without changing its field or any of its loop occurrences. -/
theorem inner_ring_data (v : ValidInput) :
    ∃ b : ℂ → ℂ, RingChart 0 (inside v.r.1.2) (flat v.r.1.2.trace) v.r.2.1 b ∧
      ContinuousOn b (P615.cring 0) ∧ InjOn b (P615.cring 0) ∧
      v.r.core.1 = chg 2 pWin b v.r.1.1.1 ∧
      LoopsThrough b (ring 0) (pt '' inside v.r.1.2) v.r.1.1.2 v.r.core.2 := by
  obtain ⟨a, ha, _⟩ := v.hole.inner
  obtain ⟨b, hb, hc, hi⟩ := P612.exists_closed_inner v.hole.simple
    (old_loop_avoids_pole v) v.hole.around (P613.chart_root_mem ha)
  exact ⟨b, hb, hc, hi, P613.inner_data v.hole hb⟩

/-- The outside on the two-ended sphere is a punctured disk, and its inverted
map has a continuous injective representative on the closed disk. -/
theorem outer_ring_data (v : ValidInput) :
    ∃ c g : ℂ → ℂ,
      RingChart 0 (outside deletedPlane v.r.1.2) (flat v.r.1.2.trace) v.r.2.1 c ∧
      v.r.rim.core.1 = chg 2 pWin c v.r.1.1.1 ∧
      LoopsThrough c (ring 0) (pt '' outside deletedPlane v.r.1.2) v.r.1.1.2 v.r.rim.core.2 ∧
      ContinuousOn g (P615.cring 0) ∧ InjOn g (P615.cring 0) ∧
      RingChart 0 ((fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane v.r.1.2)
        ((fun z : ℂ => z⁻¹) ⁻¹' flat v.r.1.2.trace) v.r.2.1⁻¹ g ∧
      EqOn (fun z => (c z)⁻¹) g (ring 0 ∪ S04.boundaryCircle) := by
  obtain ⟨c, hc, _, hf, hl, _⟩ := v.hole.outer
  have hzero := outer_radius_zero v
  rw [hzero, norm_zero] at hc hl
  have hp := old_loop_avoids_pole v
  have h0 : (0 : ℂ) ∈ InteractingSLE.WangWu.jordanIn (P39.planeTrace v.r.1.2) := by
    rw [← P615.flat_interior v.hole.simple hp]
    exact v.hole.around
  have hU : (0 : ℂ) ∉ outside deletedPlane v.r.1.2 := by
    rw [P613.exterior_domain v.hole.simple hp v.hole.around]
    exact fun hz => hz.2 h0.2
  obtain ⟨g, hg, hgc, hgi⟩ := P613.inverted_exterior_chart v.hole.simple hp
    v.hole.around (P613.chart_root_mem hc)
  refine ⟨c, g, hc, ?_, hl, hgc, hgi, hg, ?_⟩
  · have he := congrFun hf 0
    simpa only [Rim.core, rimFields, hzero, norm_zero, radius, le_refl, ↓reduceDIte, ↓reduceIte] using he
  · exact (P615.chart_unique hg hgc hgi (P613.ringChart_inv hc hU h0.1)).2

#print axioms outer_radius_zero
#print axioms inner_ring_data
#print axioms outer_ring_data
end CriticalFK.P622
