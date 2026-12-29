import CriticalFK.F01Interior

/-! On a face interior, an arbitrary oriented flat chart has an affine transition. -/

noncomputable section
open Set Filter Topology

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem flatChart_interior_affine (e : OpenPartialHomeomorph P.Space ℂ)
    (he : P.IsFlatChart e) (i : Fin n) {p : Triangle} (hp : IsInterior p)
    (hx : P.face i p ∈ e.source) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧
      ∀ᶠ y in 𝓝 (P.face i p), e y = a * P.interiorChart i y + b := by
  obtain ⟨a, b, ha, hab⟩ := he.2 i p hx
  refine ⟨a, b, ha, ?_⟩
  have hsub : ContinuousAt (Subtype.val : TriangleInterior → Triangle) ⟨p, hp⟩ :=
    continuous_subtype_val.continuousAt
  have hlocal := hsub.eventually hab
  change ∀ᶠ y in 𝓝 (P.interiorFace i ⟨p, hp⟩), e y = a * P.interiorChart i y + b
  rw [← (P.interiorFace_openEmbedding i).map_nhds_eq ⟨p, hp⟩]
  change ∀ᶠ q : TriangleInterior in 𝓝 ⟨p, hp⟩,
    e (P.face i q.val) = a * P.interiorChart i (P.face i q.val) + b
  filter_upwards [hlocal] with q hq
  rw [P.interiorChart_apply i q.property]
  exact hq.2

theorem flatChart_to_interior_affine (e : OpenPartialHomeomorph P.Space ℂ)
    (he : P.IsFlatChart e) (i : Fin n) {p : Triangle} (hp : IsInterior p)
    (hx : P.face i p ∈ e.source) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ᶠ z in 𝓝 (e (P.face i p)),
      P.interiorChart i (e.symm z) = (z - b) / a := by
  obtain ⟨a, b, ha, hab⟩ := P.flatChart_interior_affine e he i hp hx
  have hane : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    norm_num at ha
  refine ⟨a, b, hane, ?_⟩
  have hs : Tendsto e.symm (𝓝 (e (P.face i p))) (𝓝 (P.face i p)) := by
    have h := e.continuousAt_symm (e.map_source hx)
    simpa only [ContinuousAt, e.left_inv hx] using h
  filter_upwards [hs.eventually hab, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt
  rw [e.right_inv hzt] at hz
  apply (eq_div_iff hane).mpr
  linear_combination -hz

theorem flatChart_to_interior_differentiable (e : OpenPartialHomeomorph P.Space ℂ)
    (he : P.IsFlatChart e) (i : Fin n) {p : Triangle} (hp : IsInterior p)
    (hx : P.face i p ∈ e.source) :
    DifferentiableAt ℂ (fun z => P.interiorChart i (e.symm z)) (e (P.face i p)) := by
  obtain ⟨a, b, _, hab⟩ := P.flatChart_to_interior_affine e he i hp hx
  have hd : DifferentiableAt ℂ (fun z : ℂ => (z - b) / a) (e (P.face i p)) := by fun_prop
  exact hd.congr_of_eventuallyEq hab

/-- Holomorphicity of a function in the face chart transfers to every flat chart. -/
theorem flatChart_differentiable_of_interior (e : OpenPartialHomeomorph P.Space ℂ)
    (he : P.IsFlatChart e) (i : Fin n) {p : Triangle} (hp : IsInterior p)
    (hx : P.face i p ∈ e.source) (f : P.Space → ℂ)
    (hf : DifferentiableAt ℂ (fun z => f ((P.interiorChart i).symm z)) (triangleCoord p)) :
    DifferentiableAt ℂ (fun z => f (e.symm z)) (e (P.face i p)) := by
  have hsource := P.face_mem_interiorChart i hp
  have hvalue : P.interiorChart i (e.symm (e (P.face i p))) = triangleCoord p := by
    rw [e.left_inv hx, P.interiorChart_apply i hp]
  have hf' : DifferentiableAt ℂ (fun z => f ((P.interiorChart i).symm z))
      (P.interiorChart i (e.symm (e (P.face i p)))) := hvalue.symm ▸ hf
  have hcomp := hf'.comp (e (P.face i p)) (P.flatChart_to_interior_differentiable e he i hp hx)
  apply hcomp.congr_of_eventuallyEq
  have hs : Tendsto e.symm (𝓝 (e (P.face i p))) (𝓝 (P.face i p)) := by
    have h := e.continuousAt_symm (e.map_source hx)
    simpa only [ContinuousAt, e.left_inv hx] using h
  filter_upwards [hs.eventually ((P.interiorChart i).open_source.mem_nhds hsource)] with z hz
  simp only [Function.comp_apply, (P.interiorChart i).left_inv hz]

end CriticalFK.F01.SidePairing
