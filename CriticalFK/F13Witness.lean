import CriticalFK.F13Definitions
import ParameterizedWalk.Path.PathSpaceLaws

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

theorem ghpEDist_le_of_witness {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} {ε : ℝ}
    (hε : 0 < ε) (h : CouplingWitness μ ν ε) :
    ghpEDist μ ν ≤ ENNReal.ofReal ε := by
  rcases h with ⟨R, _, hcover, hdis, π, hπ, hleft, hright, hbad⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hxy⟩ := hcover.1 x
  letI : Nonempty R := ⟨⟨(x, y), hxy⟩⟩
  let l : R → X := fun p => p.1.1
  let r : R → Y := fun p => p.1.2
  let m := glueMetricApprox l r ε hε (fun p q => hdis p p.2 q q.2)
  letI : MetricSpace (X ⊕ Y) := m
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  have hl : Isometry (Sum.inl : X → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  have hr : Isometry (Sum.inr : Y → X ⊕ Y) := Isometry.of_dist_eq fun _ _ => rfl
  let a : Ambient X Y := ⟨m, hl, hr⟩
  have hpair : ∀ p ∈ R, dist (Sum.inl p.1) (Sum.inr p.2) = ε := by
    intro p hp
    exact glueDist_glued_points l r ε ⟨p, hp⟩
  refine iInf_le_of_le a (max_le ?_ ?_)
  · apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hcover.1 x
      refine ⟨Sum.inr y, ⟨y, rfl⟩, ?_⟩
      rw [edist_dist, hpair (x, y) hy]
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hcover.2 y
      refine ⟨Sum.inl x, ⟨x, rfl⟩, ?_⟩
      rw [edist_comm, edist_dist, hpair (x, y) hx]
  · apply ParameterizedWalk.levyProkhorovEDist_map_le_of_coupling_prod hleft hright
      hl.continuous.measurable.aemeasurable hr.continuous.measurable.aemeasurable
    refine (measure_mono ?_).trans hbad
    intro p hp hpR
    have heq : edist (Sum.inl p.1) (Sum.inr p.2) = ENNReal.ofReal ε := by
      rw [edist_dist, hpair p hpR]
    change ENNReal.ofReal ε < edist (Sum.inl p.1) (Sum.inr p.2) at hp
    rw [heq] at hp
    exact lt_irrefl _ hp

end CriticalFK.F13
