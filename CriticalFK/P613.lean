import CriticalFK.P613Disk
import CriticalFK.P613Surround
import CriticalFK.P613Next

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P613
open ST3 S49

theorem nest_unique_depth (H : S43.NestedDisk) :
    ∀ᵐ Γ ∂nest, ∀ n, ∃! L, counting (aroundAt n) Γ = Measure.dirac L := by
  obtain ⟨W, hW, he, F, hF, hmap, hr⟩ := nest_spec H
  have h0 : (0 : ℂ) ∈ points W := by
    have hz : pt 0 ∈ onSphere W := by
      rw [he]
      exact ⟨0, by norm_num [Metric.mem_ball], rfl⟩
    obtain ⟨z, hzW, hez⟩ := hz
    have ez : z = 0 := OnePoint.coe_injective hez
    exact ez ▸ hzW
  letI : StandardBorelSpace LoopCollection := P39.collection_standardBorel
  letI : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  letI := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hW)) 0
  change ∀ᵐ Γ ∂(nestP : Measure LoopCollection), _
  rw [← hmap]
  apply Lib.N7_3OnePass.ae_map_of_ae hF
  filter_upwards [hr, ae_point_children hW 0 0] with h hh hc n
  letI := surrounding_infinite hW.2 h0 hc hh.1
  exact counting_depth_dirac n
    (unique_depth hW.2.isCompact_closure hh.2 (readout_trace_bound hh.1 hW.2) n)

theorem E2_count_of (h : CriticalFK.S43.NestedDisk) : CriticalFK.S49.E2_count :=
  ⟨measurable_counting_around, measurable_counting_aroundAt,
    nest_counting_partition h, nest_unique_depth h⟩

#print axioms E2_count_of
end CriticalFK.P613
