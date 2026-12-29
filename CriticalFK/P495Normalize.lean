import CriticalFK.P495RoundCharts

/-! P495: normalizing the two geometric witnesses by fixed extensions of the cut charts. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem PositiveSphere.inverse {H : Sphere ≃ₜ Sphere} (hH : PositiveSphere H) :
    PositiveSphere H.symm := by
  have h := hH.comp (ContinuousMap.Homotopic.refl
    (⟨H.symm, H.symm.continuous⟩ : C(Sphere, Sphere)))
  have he : (⟨H, H.continuous⟩ : C(Sphere, Sphere)).comp
      ⟨H.symm, H.symm.continuous⟩ = ContinuousMap.id Sphere := by
    ext z
    exact H.apply_symm_apply z
  rw [he] at h
  exact h.symm

theorem placed_post {x : FiniteSample} {G : Source x ≃ₜ Sphere}
    {η : SourceLoop x → ParametrizedLoop} (h : P191.Placed x G η)
    {H : Sphere ≃ₜ Sphere} (hH : PositiveSphere H) :
    P191.Placed x (G.trans H) (postTour H η) := by
  refine ⟨PositivePlacement.post h.1 hH, fun i => ⟨H.injective.comp (h.2 i).1, ?_⟩⟩
  change range (H ∘ η i) = _
  rw [range_comp, (h.2 i).2, image_image]
  rfl

theorem postTour_inverse (H : Sphere ≃ₜ Sphere) {I : Type*} (η : I → ParametrizedLoop) :
    postTour H (postTour H.symm η) = η := by
  funext i
  ext t
  exact H.apply_symm_apply _

theorem normalized_image {X : Type*} [TopologicalSpace X]
    (G : X ≃ₜ Sphere) (H : Sphere ≃ₜ Sphere) {A : Set X} {B : Set Sphere}
    (h : G '' A = H '' B) : (G.trans H.symm) '' A = B := by
  change (H.symm ∘ G) '' A = B
  calc
    (H.symm ∘ G) '' A = H.symm '' (G '' A) := (image_image H.symm G A).symm
    _ = H.symm '' (H '' B) := congrArg (fun S => H.symm '' S) h
    _ = B := by
      simp only [image_image, H.symm_apply_apply]
      change id '' B = B
      exact image_id B

theorem chart_round_blue {r : CutRecord} (hr : RecordGood r) (side : Bool)
    (H : Sphere ≃ₜ Sphere)
    (ho : H '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) = sideDomain r.1.2.2.1 (recordSide r side))
    (hS : H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side))) :
    H '' (if side then closedDiscᶜ else OnePoint.some '' Metric.ball (0 : ℂ) 1) =
      sideDomain r.1.2.2.1 r.1.2.2.2 := by
  cases side
  · exact ho
  · simp only [↓reduceIte, H.image_compl, hS,
      sideDomain_compl_closure hr.central_simple hr.central_planar,
      recordSide, Bool.not_not]

theorem normalize_placement {x : FiniteMarked} {r : CutRecord} (hr : RecordGood r)
    (side : Bool) {G : Source x.1 ≃ₜ Sphere} {η : SourceLoop x.1 → ParametrizedLoop}
    (hg : P191.Placed x.1 G η)
    (hgr : G '' P191.sourceTrace x.1 x.2.1 = r.1.2.2.1.trace)
    (hgb : G '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 = sideDomain r.1.2.2.1 r.1.2.2.2)
    (H : Sphere ≃ₜ Sphere) (hp : PositiveSphere H)
    (hR : H '' (OnePoint.some '' Metric.sphere (0 : ℂ) 1) = r.1.2.2.1.trace)
    (hO : H '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) = sideDomain r.1.2.2.1 (recordSide r side))
    (hS : H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side))) :
    ∃ p : RoundPlacement x side, p.place.trans H = G ∧ postTour H p.tour = η := by
  let p : RoundPlacement x side := ⟨G.trans H.symm, postTour H.symm η,
    placed_post hg hp.inverse, normalized_image G H (hgr.trans hR.symm),
    normalized_image G H (hgb.trans (chart_round_blue hr side H hO hS).symm)⟩
  refine ⟨p, ?_, postTour_inverse H η⟩
  ext z
  exact H.apply_symm_apply _

#print axioms normalize_placement
end CriticalFK.P495
