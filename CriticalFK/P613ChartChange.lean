import CriticalFK.P613Exterior

/-! P613: changes of charts, including their loop boundary. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49

def edgeChange (r : ℝ) (a b : ℂ → ℂ) : ℂ → ℂ :=
  b ∘ Function.invFunOn a (ring r ∪ S04.boundaryCircle)

theorem edgeChange_apply {r : ℝ} {a b : ℂ → ℂ}
    (hi : InjOn a (ring r ∪ S04.boundaryCircle)) {z : ℂ}
    (hz : z ∈ ring r ∪ S04.boundaryCircle) : edgeChange r a b (a z) = b z := by
  simp only [edgeChange, Function.comp_apply, hi.leftInvOn_invFunOn hz]

theorem edgeChange_image {r : ℝ} {a b : ℂ → ℂ}
    (hi : InjOn a (ring r ∪ S04.boundaryCircle)) {A : Set ℂ}
    (hA : A ⊆ ring r ∪ S04.boundaryCircle) :
    edgeChange r a b '' (a '' A) = b '' A := by
  rw [← image_comp]
  exact image_congr fun z hz => edgeChange_apply hi (hA hz)

theorem edgeChange_inj {r : ℝ} {a b : ℂ → ℂ}
    (hi : InjOn a (ring r ∪ S04.boundaryCircle))
    (hi' : InjOn b (ring r ∪ S04.boundaryCircle)) :
    InjOn (edgeChange r a b) (a '' (ring r ∪ S04.boundaryCircle)) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  rw [edgeChange_apply hi hz, edgeChange_apply hi hw] at he
  exact congrArg a (hi' hz hw he)

theorem edgeChange_cont {r : ℝ} {a b : ℂ → ℂ}
    (hb : ContinuousOn b (ring r ∪ S04.boundaryCircle))
    (ha : ContinuousOn (Function.invFunOn a (ring r ∪ S04.boundaryCircle))
      (a '' (ring r ∪ S04.boundaryCircle))) :
    ContinuousOn (edgeChange r a b) (a '' (ring r ∪ S04.boundaryCircle)) :=
  hb.comp ha (fun _ hz => Function.invFunOn_mem hz)

theorem edgeChange_hol {r : ℝ} {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (ring r)) (hb : DifferentiableOn ℂ b (ring r))
    (hi : InjOn a (ring r ∪ S04.boundaryCircle)) :
    DifferentiableOn ℂ (edgeChange r a b) (a '' ring r) := by
  apply hb.comp (inverse_hol (P615.isOpen_ring r) subset_union_left ha hi)
  rintro _ ⟨z, hz, rfl⟩
  rw [hi.leftInvOn_invFunOn (Or.inl hz)]
  exact hz

theorem edgeChange_root {r : ℝ} {p p' : ℂ} {a b : ℂ → ℂ}
    (hi : InjOn a (ring r ∪ S04.boundaryCircle)) (ha : a 1 = p) (hb : b 1 = p') :
    edgeChange r a b p = p' := by
  rw [← ha, edgeChange_apply hi (Or.inr (by show ‖(1 : ℂ)‖ = 1; simp)), hb]

/-- The map on one side, including the common seam. -/
structure SideMap (U K U' K' : Set ℂ) (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f U
  cont : ContinuousOn f (U ∪ K)
  inj : InjOn f (U ∪ K)
  image : f '' U = U'
  edge : f '' K = K'

theorem chart_sideMap {r : ℝ} {U K U' K' : Set ℂ} {p p' : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart r U K p a) (hb : RingChart r U' K' p' b)
    (hc : ContinuousOn (Function.invFunOn a (ring r ∪ S04.boundaryCircle))
      (a '' (ring r ∪ S04.boundaryCircle))) : SideMap U K U' K' (edgeChange r a b) := by
  have he : a '' (ring r ∪ S04.boundaryCircle) = U ∪ K := by
    rw [image_union, ha.image, ha.edge]
  refine ⟨?_, he ▸ edgeChange_cont hb.cont hc, he ▸ edgeChange_inj ha.inj hb.inj, ?_, ?_⟩
  · exact ha.image ▸ edgeChange_hol ha.hol hb.hol ha.inj
  · rw [← ha.image, edgeChange_image ha.inj subset_union_left, hb.image]
  · rw [← ha.edge, edgeChange_image ha.inj subset_union_right, hb.edge]

#print axioms chart_sideMap
end CriticalFK.P613
