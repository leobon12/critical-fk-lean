import CriticalFK.F01FlatInterior

/-! Transfer a local formula on a triangle to the open face coordinate. -/

noncomputable section
open Set Filter Topology

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem differentiable_face_chart_of_formula (i : Fin n) {p : Triangle} (hp : IsInterior p)
    (f : P.Space → ℂ) (G : ℂ → ℂ) (hG : DifferentiableAt ℂ G (triangleCoord p))
    (hformula : ∀ᶠ q in 𝓝 p, f (P.face i q) = G (triangleCoord q)) :
    DifferentiableAt ℂ (fun z => f ((P.interiorChart i).symm z)) (triangleCoord p) := by
  have hsub : ContinuousAt (Subtype.val : TriangleInterior → Triangle) ⟨p, hp⟩ :=
    continuous_subtype_val.continuousAt
  have hlocal := hsub.eventually hformula
  apply hG.congr_of_eventuallyEq
  change ∀ᶠ z in 𝓝 (interiorCoord ⟨p, hp⟩), f ((P.interiorChart i).symm z) = G z
  rw [← interiorCoord_openEmbedding.map_nhds_eq ⟨p, hp⟩]
  change ∀ᶠ q : TriangleInterior in 𝓝 ⟨p, hp⟩,
    f ((P.interiorChart i).symm (interiorCoord q)) = G (interiorCoord q)
  filter_upwards [hlocal] with q hq
  have hinv : (P.interiorChart i).symm (interiorCoord q) = P.face i q.val := by
    change (P.interiorChart i).symm (triangleCoord q.val) = _
    rw [← P.interiorChart_apply i q.property]
    exact (P.interiorChart i).left_inv (P.face_mem_interiorChart i q.property)
  rw [hinv]
  exact hq

theorem flatChart_differentiable_from_interior (e : OpenPartialHomeomorph P.Space ℂ)
    (he : P.IsFlatChart e) (i : Fin n) {p : Triangle} (hp : IsInterior p)
    (hx : P.face i p ∈ e.source) :
    DifferentiableAt ℂ (fun z => e ((P.interiorChart i).symm z)) (triangleCoord p) := by
  obtain ⟨a, b, _, hab⟩ := he.2 i p hx
  apply P.differentiable_face_chart_of_formula i hp e (fun z => a * z + b)
  · fun_prop
  · filter_upwards [hab] with q hq
    exact hq.2

end CriticalFK.F01.SidePairing
