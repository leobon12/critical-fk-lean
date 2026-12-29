import CriticalFK.P495Trace
import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.SphereTopology

/-! P495: extension of the actual closed cut charts, retaining their values. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P495
open S08 ST3

theorem closureExtension_continuous (e : SphereClosureMap) :
    ContinuousOn (closureExtension e) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply e.continuous.congr
  intro z
  change e z = closureExtension e z
  simp only [closureExtension, dite_eq_left z.property]

theorem closureExtension_injective {e : SphereClosureMap} (h : Function.Injective e) :
    InjOn (closureExtension e) (closedBall 0 1) := by
  intro z hz w hw he
  have h1 : closureExtension e z = e ⟨z, hz⟩ := dite_eq_left hz
  have h2 : closureExtension e w = e ⟨w, hw⟩ := dite_eq_left hw
  exact congrArg Subtype.val (h (h1.symm.trans (he.trans h2)))

theorem InteriorCut_image {γ : ℝ} {x : PalmPoint} {b : Bool}
    {d : S04.DiskState} {e : SphereClosureMap} (h : InteriorCut γ x b d e) :
    closureExtension e '' ball 0 1 = sideDomain x.2.1 b := by
  obtain ⟨M, φ, -, -, -, him, he, -⟩ := h
  rw [← him]
  exact image_congr he

/-- No orientation is asserted by this topological extension lemma. -/
theorem sphere_disk_extension {v : ℂ → Sphere}
    (hc : ContinuousOn v (closedBall 0 1)) (hi : InjOn v (closedBall 0 1))
    (ho : IsOpen (v '' ball 0 1)) {p : Sphere} (hp : p ∉ v '' closedBall 0 1) :
    ∃ H : Sphere ≃ₜ Sphere, ∀ z ∈ closedBall (0 : ℂ) 1, H (OnePoint.some z) = v z := by
  obtain ⟨E, hE⟩ : ∃ E : Sphere ≃ₜ Sphere, E p = OnePoint.infty := by
    cases p using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe z => exact ⟨IGBlueprint.Lib.SphereTopology.toPole z,
        IGBlueprint.Lib.SphereTopology.toPole_self z⟩
  let w : ℂ → ℂ := fun z => P192.planeValue (E (v z))
  have hfinite (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : E (v z) ≠ OnePoint.infty := by
    intro he
    exact hp ⟨z, hz, E.injective (he.trans hE.symm)⟩
  have hw (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      OnePoint.some (w z) = E (v z) := P192.coe_planeValue (hfinite z hz)
  have hwc : ContinuousOn w (closedBall 0 1) := fun z hz =>
    (P192.planeValue_continuousAt (hfinite z hz)).comp_continuousWithinAt (f := E ∘ v)
      (E.continuous.comp_continuousOn hc z hz)
  have hwi : InjOn w (closedBall 0 1) := by
    intro z hz u hu he
    apply hi hz hu
    apply E.injective
    rw [← hw z hz, ← hw u hu, he]
  have him : w '' ball (0 : ℂ) 1 =
      (OnePoint.some : ℂ → Sphere) ⁻¹' (E '' (v '' ball 0 1)) := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨v z, ⟨z, hz, rfl⟩, (hw z (ball_subset_closedBall hz)).symm⟩
    · rintro ⟨q, ⟨z, hz, rfl⟩, he⟩
      exact ⟨z, hz, OnePoint.coe_injective ((hw z (ball_subset_closedBall hz)).trans he)⟩
  have hwo : IsOpen (w '' ball 0 1) := by
    rw [him]
    exact (E.isOpenMap _ ho).preimage OnePoint.continuous_coe
  obtain ⟨W, hW⟩ := IGBlueprint.Lib.N30_1DiskEmbedding.exists_homeo_extending_disk hwc hwi hwo
  refine ⟨W.onePointCongr.trans E.symm, fun z hz => ?_⟩
  change E.symm (OnePoint.some (W z)) = v z
  rw [hW hz, hw z hz, E.symm_apply_apply]

/-- The closed image is exactly the closure of the open image. -/
theorem closureExtension_image_closed (e : SphereClosureMap) :
    closureExtension e '' closedBall (0 : ℂ) 1 =
      closure (closureExtension e '' ball 0 1) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  calc
    _ = closureExtension e '' closure (ball 0 1) := congrArg _ hcl.symm
    _ = _ := image_closure_of_isCompact
      (hcl.symm ▸ isCompact_closedBall (0 : ℂ) 1)
      (hcl.symm ▸ closureExtension_continuous e)

#print axioms sphere_disk_extension
#print axioms closureExtension_image_closed
end CriticalFK.P495
