import CriticalFK.P902Outline
import CriticalFK.P607Charts

/-! Rooted disk coordinates and closed sphere charts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P902
open S49 P622 S04

def rootBack (z : ℂ) (hz : ‖z‖ < 1) (l w : ℂ) : ℂ :=
  l * autMap (P607.toPoint z hz) w

lemma root_norm {z : ℂ} (hz : ‖z‖ < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖rootMap z w‖ ≤ 1 := by
  rw [← P607.fromPoint_map hz]
  exact P88.autMap_le _ hw

lemma root_lt {z : ℂ} (hz : ‖z‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖rootMap z w‖ < 1 := by
  rw [← P607.fromPoint_map hz]
  exact P88.autMap_lt _ hw

lemma rootBack_cancel {z l w : ℂ} (hz : ‖z‖ < 1) (hl : ‖l‖ = 1)
    (hw : ‖w‖ ≤ 1) : rootBack z hz l (rootMap z (w / l)) = w := by
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; norm_num)
  have hwl : ‖w / l‖ ≤ 1 := by simpa [norm_div, hl] using hw
  rw [rootBack, ← P607.fromPoint_map hz]
  change l * autMap (P607.toPoint z hz) (autMap (P88.autI (P607.toPoint z hz)) (w / l)) = w
  rw [P88.autMap_autI _ hwl, mul_div_cancel₀ _ hl0]

lemma rootBack_maps {z l : ℂ} (hz : ‖z‖ < 1) (hl : ‖l‖ = 1) :
    MapsTo (rootBack z hz l) (closedBall 0 1) (closedBall 0 1) := by
  intro w hw
  rw [mem_closedBall_zero_iff, rootBack, norm_mul, hl, one_mul]
  exact P88.autMap_le _ (mem_closedBall_zero_iff.1 hw)

lemma rootBack_maps_ball {z l : ℂ} (hz : ‖z‖ < 1) (hl : ‖l‖ = 1) :
    MapsTo (rootBack z hz l) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff, rootBack, norm_mul, hl, one_mul]
  exact P88.autMap_lt _ (mem_ball_zero_iff.1 hw)

lemma rootBack_image {z l : ℂ} (hz : ‖z‖ < 1) (hl : ‖l‖ = 1) :
    rootBack z hz l '' ball 0 1 = ball 0 1 := by
  apply subset_antisymm (rootBack_maps_ball hz hl).image_subset
  intro w hw
  refine ⟨rootMap z (w / l), ?_, rootBack_cancel hz hl (mem_ball_zero_iff.1 hw).le⟩
  rw [mem_ball_zero_iff]
  exact root_lt hz (by simpa [norm_div, hl] using mem_ball_zero_iff.1 hw)

lemma rootBack_inj {z l : ℂ} (hz : ‖z‖ < 1) (hl : ‖l‖ = 1) :
    InjOn (rootBack z hz l) (closedBall 0 1) := by
  intro w hw u hu he
  have hl0 : l ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; norm_num)
  have he' := mul_left_cancel₀ hl0 he
  have h := congrArg (autMap (P88.autI (P607.toPoint z hz))) he'
  simpa only [P88.autI_autMap _ (mem_closedBall_zero_iff.1 hw),
    P88.autI_autMap _ (mem_closedBall_zero_iff.1 hu)] using h

lemma rootBack_cont {z : ℂ} (hz : ‖z‖ < 1) (l : ℂ) :
    ContinuousOn (rootBack z hz l) (closedBall 0 1) := by
  have hc : ContinuousOn (autMap (P607.toPoint z hz)) (closedBall 0 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro w hw
    exact P88.one_sub_ne (P607.toPoint z hz).2.1 (mem_closedBall_zero_iff.1 hw)
  exact continuousOn_const.mul hc

lemma rootBack_hol {z : ℂ} (hz : ‖z‖ < 1) (l : ℂ) :
    DifferentiableOn ℂ (rootBack z hz l) (ball 0 1) :=
  (P88.autMap_diff _).const_mul l

lemma closed_side (v : ValidInput) (s : Bool) {z l : ℂ}
    (hz : ‖z‖ < 1) (hl : ‖l‖ = 1) (N : ST3.Sphere ≃ₜ ST3.Sphere)
    (hN : ST2.IsMobius N) (f c : ℂ → ℂ)
    (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (him : (fun w => N (pt (f w))) '' ball 0 1 = S08.sideDomain v.L s)
    (hv : ∀ w ∈ ring 0, N (pt (f w)) = v.M.symm (pt (c w))) :
    SideChart v s z l c := by
  let φ : ℂ → ℂ := f ∘ rootBack z hz l
  have hφc : ContinuousOn φ (closedBall 0 1) :=
    hc.comp (rootBack_cont hz l) (rootBack_maps hz hl)
  let e : S08.SphereClosureMap :=
    ⟨fun w => N (pt (φ w)),
      (N.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn hφc)).domRestrict⟩
  have he (w : ℂ) (hw : w ∈ closedBall 0 1) :
      S08.closureExtension e w = N (pt (φ w)) := by
    simp [S08.closureExtension, hw, e]
    rfl
  refine ⟨e, ?_, ?_, N, φ, hN,
    hd.comp (rootBack_hol hz l) (rootBack_maps_ball hz hl), ?_, ?_, ?_⟩
  · intro w u h
    apply Subtype.ext
    apply rootBack_inj hz hl w.property u.property
    apply hi (rootBack_maps hz hl w.property) (rootBack_maps hz hl u.property)
    exact OnePoint.coe_injective (N.injective h)
  · intro w hw
    have hwn : ‖w‖ ≤ 1 := hw.2.le
    have hr : rootMap z (w / l) ∈ closedBall 0 1 :=
      mem_closedBall_zero_iff.2 (root_norm hz (by simpa [norm_div, hl] using hwn))
    rw [he _ hr]
    change N (pt (f (rootBack z hz l (rootMap z (w / l))))) = _
    rw [rootBack_cancel hz hl hwn]
    exact hv w hw
  · exact hi.comp (rootBack_inj hz hl |>.mono ball_subset_closedBall)
      (fun w hw => ball_subset_closedBall (rootBack_maps_ball hz hl hw))
  · change ((fun w => N (pt (f w))) ∘ rootBack z hz l) '' ball 0 1 = _
    rw [image_comp, rootBack_image hz hl]
    exact him
  · intro w hw
    exact he w (ball_subset_closedBall hw)

end CriticalFK.P902
