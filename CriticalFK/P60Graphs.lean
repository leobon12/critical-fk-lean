import CriticalFK.ST4Common
import Mathlib.Topology.Sets.VietorisTopology

noncomputable section
open Set Topology MeasureTheory
open scoped Classical NNReal

namespace CriticalFK.P60

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

/-- The clipped graph of any continuous real function on a nonempty compact space. -/
def compactGraph (d : C(X, ℝ)) : TopologicalSpace.NonemptyCompacts (X × ℝ≥0) :=
  (⟨⟨univ, isCompact_univ⟩, Set.univ_nonempty⟩ :
    TopologicalSpace.NonemptyCompacts X).map (fun x => (x, Real.toNNReal (d x)))
      (by fun_prop)

theorem compactGraph_spec (d : C(X, ℝ)) :
    (compactGraph d : Set (X × ℝ≥0)) = {p | p.2 = Real.toNNReal (d p.1)} := by
  ext p
  change (∃ x, x ∈ (univ : Set X) ∧ (x, Real.toNNReal (d x)) = p) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, mem_univ _, Prod.ext rfl h.symm⟩

theorem compactGraph_continuous : Continuous (compactGraph (X := X)) := by
  apply Continuous.nonemptyCompacts_map' continuous_const
  change Continuous (fun p : C(X, ℝ) × X => (p.2, Real.toNNReal (p.1 p.2)))
  fun_prop

private def graphPoint (p : (ST3.Sphere × ST3.Sphere) × ℝ≥0) : ST3.GraphPoint :=
  ⟨p.1.1, p.1.2, p.2⟩

private theorem graphPoint_continuous : Continuous graphPoint := by
  apply LipschitzWith.continuous (K := 3)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change ST3.rho p.1.1 q.1.1 + ST3.rho p.1.2 q.1.2 +
    |(p.2 : ℝ) - q.2| ≤
    3 * max (max (ST3.rho p.1.1 q.1.1) (ST3.rho p.1.2 q.1.2))
      |(p.2 : ℝ) - q.2|
  have h₁ := (le_max_left (ST3.rho p.1.1 q.1.1) (ST3.rho p.1.2 q.1.2)).trans
    (le_max_left _ |(p.2 : ℝ) - q.2|)
  have h₂ := (le_max_right (ST3.rho p.1.1 q.1.1) (ST3.rho p.1.2 q.1.2)).trans
    (le_max_left _ |(p.2 : ℝ) - q.2|)
  have h₃ := le_max_right (max (ST3.rho p.1.1 q.1.1) (ST3.rho p.1.2 q.1.2))
    |(p.2 : ℝ) - q.2|
  linarith

def sphereGraph (d : C(ST3.Sphere × ST3.Sphere, ℝ)) : ST3.DistanceGraph :=
  (compactGraph d).map graphPoint graphPoint_continuous

theorem sphereGraph_spec (d : C(ST3.Sphere × ST3.Sphere, ℝ)) :
    ST4.IsFullGraph d (sphereGraph d) := by
  ext p
  change (∃ x, x ∈ (compactGraph d : Set _) ∧ graphPoint x = p) ↔ _
  rw [compactGraph_spec]
  constructor
  · rintro ⟨⟨⟨x, y⟩, r⟩, h, rfl⟩
    exact h
  · intro hp
    exact ⟨((p.first, p.second), p.height), hp, rfl⟩

theorem FullGraphExists_of : ST4.FullGraphExists :=
  fun d => ⟨sphereGraph d, sphereGraph_spec d⟩

theorem fullGraph_eq_sphereGraph : ST4.fullGraph = sphereGraph := by
  funext d
  apply TopologicalSpace.NonemptyCompacts.ext
  exact (ST4.fullGraph_spec_of FullGraphExists_of d).trans (sphereGraph_spec d).symm

theorem fullGraph_continuous : Continuous ST4.fullGraph := by
  rw [fullGraph_eq_sphereGraph]
  exact graphPoint_continuous.nonemptyCompacts_map.comp compactGraph_continuous

theorem FullGraphMeasurable_of : ST4.FullGraphMeasurable :=
  fullGraph_continuous.measurable

end CriticalFK.P60
