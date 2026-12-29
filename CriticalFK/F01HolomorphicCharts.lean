import CriticalFK.F01FaceHolomorphic
import CriticalFK.F01FaceFormula
import CriticalFK.F01VertexCoverage
import CriticalFK.F01EdgeChart

/-! Holomorphic local coordinates at all points of the polyhedral sphere. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

/-- A genuine open chart whose coordinate is holomorphic in every flat chart
on their overlap. This imposes no global coordinate as an input. -/
def IsHolomorphicChart (c : OpenPartialHomeomorph P.Space ℂ) : Prop :=
  ∀ (e : OpenPartialHomeomorph P.Space ℂ), P.IsFlatChart e →
    ∀ z ∈ e.target, e.symm z ∈ c.source →
      DifferentiableAt ℂ (fun w => c (e.symm w)) z

theorem IsFlatChart.holomorphic (S : P.Space ≃ₜ Sph)
    {c : OpenPartialHomeomorph P.Space ℂ} (hc : P.IsFlatChart c) : P.IsHolomorphicChart c := by
  intro e he z hz hzc
  apply P.holomorphic_flat_of_facewise S c.open_source c.continuousOn
    (fun i p hp hx => P.flatChart_differentiable_from_interior c hc i hp hx) e he z hz hzc

theorem vertexChart_differentiable_from_interior (S : P.Space ≃ₜ Sph) (s : Fin n × Fin 3)
    (i : Fin n) (p : Triangle) (hp : IsInterior p)
    (hx : P.face i p ∈ (P.vertexChart S s).source) :
    DifferentiableAt ℂ (fun z => P.vertexChart S s ((P.interiorChart i).symm z))
      (triangleCoord p) := by
  obtain ⟨k, hki, hnear⟩ := P.vertexChart_source_faces S s i p hx
  subst i
  let j := (P.vertexCorner s k).2
  obtain ⟨a, b, _, hab⟩ := sideReparam_affine j
  have hne : triangleCoord (sideReparam j p) ≠ 0 := by
    intro hz
    have he : sideReparam j p = sideReparam j (corner j) := by
      apply triangleCoord_injective
      rw [hz, sideReparam_corner_self, triangleCoord_corner_zero]
    exact interior_not_corner hp ⟨j, (sideReparam j).injective he⟩
  have hd := differentiableAt_conePower (P.vertexDegree s) k.val
    (triangleCoord_mem_wedge (sideReparam j p)) hne
  rw [hab p] at hd
  apply P.differentiable_face_chart_of_formula (P.vertexCorner s k).1 hp
    (P.vertexChart S s) (fun z => conePower (P.vertexDegree s) k.val (a * z + b))
  · have haff : DifferentiableAt ℂ (fun z : ℂ => a * z + b) (triangleCoord p) := by fun_prop
    exact hd.comp (f := fun z : ℂ => a * z + b) (triangleCoord p) haff
  · have hc : Continuous (fun q : Triangle => ‖triangleCoord (sideReparam j q)‖) :=
      (triangleCoord_continuous.comp (sideReparam j).continuous).norm
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hnear] with q hq
    exact (P.vertexChart_face S s k q hq).2.trans (congrArg (conePower (P.vertexDegree s) k.val) (hab q))

theorem vertexChart_holomorphic (S : P.Space ≃ₜ Sph) (s : Fin n × Fin 3) :
    P.IsHolomorphicChart (P.vertexChart S s) := by
  intro e he z hz hzc
  exact P.holomorphic_flat_of_facewise S (P.vertexChart S s).open_source
    (P.vertexChart S s).continuousOn (P.vertexChart_differentiable_from_interior S s)
    e he z hz hzc

theorem exists_holomorphicChart (S : P.Space ≃ₜ Sph) (x : P.Space) :
    ∃ c : OpenPartialHomeomorph P.Space ℂ, P.IsHolomorphicChart c ∧ x ∈ c.source := by
  by_cases hx : x ∈ P.vertices
  · obtain ⟨s, hs⟩ := hx
    refine ⟨P.vertexChart S s, P.vertexChart_holomorphic S s, ?_⟩
    rw [← hs]
    exact P.vertex_mem_vertexChart S s
  · obtain ⟨c, hc, hxc⟩ := CriticalFK.F01.exists_flatChart P ⟨S⟩ x hx
    exact ⟨c, hc.holomorphic P S, hxc⟩

end CriticalFK.F01.SidePairing
