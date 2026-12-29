import CriticalFK.P191Glue
import CriticalFK.P490Frame
import CriticalFK.P660Weld

/-! P660: the unit circle as a simple loop; its two sides. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P660
open S48 ST3

theorem ball_or_sphere : closedDisc = (OnePoint.some '' ball (0 : ℂ) 1) ∪ (OnePoint.some '' sphere (0 : ℂ) 1) := by
  rw [← image_union, ball_union_sphere]; rfl

theorem circle_component : connectedComponentIn (OnePoint.some '' sphere (0 : ℂ) 1)ᶜ (OnePoint.infty : Sphere) = closedDiscᶜ := by
  have hinf : (OnePoint.infty : Sphere) ∈ closedDiscᶜ := by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
  have hsub : (closedDiscᶜ : Set Sphere) ⊆ (OnePoint.some '' sphere (0 : ℂ) 1)ᶜ :=
    compl_subset_compl.2 (image_mono sphere_subset_closedBall)
  refine Subset.antisymm ?_ (P490.outer_connected.subset_connectedComponentIn hinf hsub)
  -- the open disc is open, so the component does not meet it
  have hop : IsOpen (OnePoint.some '' ball (0 : ℂ) 1 : Set Sphere) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hcl : IsClosed (closedDisc : Set Sphere) := ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
  intro z hz
  by_contra hzd
  rw [mem_compl_iff, not_not] at hzd
  have hzc := connectedComponentIn_subset _ _ hz
  have hzb : z ∈ OnePoint.some '' ball (0 : ℂ) 1 := by
    rw [ball_or_sphere] at hzd; exact hzd.resolve_right hzc
  have hpre := isPreconnected_connectedComponentIn (F := (OnePoint.some '' sphere (0 : ℂ) 1 : Set Sphere)ᶜ) (x := OnePoint.infty)
  obtain ⟨w, -, hw1, hw2⟩ := hpre _ _ hop hcl.isOpen_compl (fun w hw => by
      by_cases h : w ∈ closedDisc
      · rw [ball_or_sphere] at h
        exact Or.inl (h.resolve_right (connectedComponentIn_subset _ _ hw))
      · exact Or.inr h) ⟨z, hz, hzb⟩ ⟨_, mem_connectedComponentIn (hsub hinf), hinf⟩
  exact hw2 (by rw [ball_or_sphere]; exact Or.inl hw1)

theorem exists_circle : ∃ η : Loop, η.IsSimple ∧ (OnePoint.infty : Sphere) ∉ η.trace ∧
    η.trace = OnePoint.some '' sphere (0 : ℂ) 1 ∧ loopInterior η = OnePoint.some '' ball (0 : ℂ) 1 := by
  let p : ParametrizedLoop := ⟨fun t => OnePoint.some (AddCircle.toCircle t : ℂ),
    OnePoint.continuous_coe.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)⟩
  have ht : (loopOf p).trace = OnePoint.some '' sphere (0 : ℂ) 1 := by
    rw [trace_loopOf]
    ext z; constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective ⟨w, by simpa [Submonoid.unitSphere] using hw⟩
      refine ⟨t, ?_⟩
      change OnePoint.some (AddCircle.toCircle t : ℂ) = _
      rw [AddCircle.homeomorphCircle_apply] at ht
      rw [ht]
  refine ⟨loopOf p, ⟨p, rfl, fun a b h => ?_⟩, ?_, ht, ?_⟩
  · exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (OnePoint.coe_injective h))
  · rw [ht]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
  · unfold loopInterior
    rw [ht, circle_component]
    ext z
    rw [mem_compl_iff, mem_union, not_or, mem_compl_iff, not_not, ball_or_sphere]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_right h1
    · intro h
      refine ⟨?_, Or.inl h⟩
      rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, e⟩ := h
      rw [OnePoint.coe_injective e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw] at hv
      exact lt_irrefl _ hv

end CriticalFK.P660
#print axioms CriticalFK.P660.exists_circle
