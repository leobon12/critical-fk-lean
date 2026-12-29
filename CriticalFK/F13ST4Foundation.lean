import CriticalFK.F13Metric
import CriticalFK.ST4GHP

open Set Filter Topology TopologicalSpace MeasureTheory Metric

namespace CriticalFK.F13

/-- Compatibility with the topology fixed by the final Corollary 1.3 types. -/
theorem st4_ghp_foundation : ST4.GHPFoundation := by
  refine ⟨?_, ghpMetric, ?_, ?_⟩
  · intro X Y
    exact (dist_eq_out (toGHPspace X) (toGHPspace Y)).symm
  · letI : TopologicalSpace ST4.GHP := ghpMetric.toUniformSpace.toTopologicalSpace
    change (inferInstance : TopologicalSpace ST4.GHP) = generateFrom _
    have hb (x : ST4.GHP) (r : ℝ) :
        {y | ST4.ghpDistance x y < r} = ball x r := by
      ext y
      change ghpDist (Quotient.out x).measure (Quotient.out y).measure < r ↔ dist y x < r
      rw [← dist_eq_out, dist_comm]
    apply le_antisymm
    · apply le_generateFrom
      rintro _ ⟨x, r, _, rfl⟩
      rw [hb]
      exact isOpen_ball
    · rw [TopologicalSpace.le_def]
      intro U hU
      apply (@isOpen_iff_forall_mem_open ST4.GHP ST4.ghpTopology U).mpr
      intro x hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      refine ⟨ball x r, hsub, ?_, mem_ball_self hr⟩
      exact isOpen_generateFrom_of_mem ⟨x, r, hr, (hb x r).symm⟩
  · exact dist_eq_out

theorem st4_ghp_topology_eq : ST4.ghpTopology =
    ghpMetric.toUniformSpace.toTopologicalSpace := by
  obtain ⟨m, hm, hd⟩ := st4_ghp_foundation.2
  have he : m = ghpMetric := by
    apply MetricSpace.ext
    exact congrArg Dist.mk (funext fun x => funext fun y =>
      (hd x y).trans (dist_eq_out x y).symm)
  rw [he] at hm
  exact hm.symm

end CriticalFK.F13
