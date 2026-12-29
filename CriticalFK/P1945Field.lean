import CriticalFK.P1945Cell
import CriticalFK.P1853Seen
import CriticalFK.P1361Tight

/-! P1945, part 2: what holds for almost every auxiliary field holds for the signed field of almost every scene (`scene_field`), and the seed of one side of a
scene with the tapes has the law `seedLaw` (`side_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open P1854
open S10 (AuxiliaryField auxiliaryLaw)
open S44 (levelLaw)

variable {Λ : Measure Scene}

theorem face_meas : Measurable Scene.face := measurable_fst.fst
theorem field_meas : Measurable Scene.field := measurable_fst.snd.fst
theorem wall_meas : Measurable Scene.wall := measurable_fst.snd.snd

theorem class_sphere : I01.pairContinuumClass.map Prod.fst ≪ S09.sphereMarkedLaw := by
  unfold I01.pairContinuumClass
  exact Measure.absolutelyContinuous_of_le (by
    show (Measure.prod _ _).fst ≤ _
    rw [Measure.fst_prod]; exact Measure.restrict_le_self)

theorem scene_field (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h : IsScene Λ) {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) :
    ∀ᵐ S ∂Λ, R S.field := by
  obtain ⟨N,hN,hNm,hs⟩ := P1853.painted_ae hC h6 hR
  have a1 : ∀ᵐ e ∂Λ.map Scene.face, ∀ᵐ w ∂P705.paintedKernel .marks e.1, w.1 ∉ N :=
    h.sphere.ae_le (ae_of_ae_map measurable_fst.aemeasurable (class_sphere.ae_le hs))
  let v : K13.Sphered → K13.Input := fun e => (fun _ => .inl (),(e,fun _ _ => false))
  have mv : Measurable v := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have mk : Measurable fieldOf := K13.fieldPair_measurable.comp mv
  have mN : MeasurableSet {p : K13.Sphered × AuxiliaryField | p.2 ∈ N} := measurable_snd hNm
  have h2 : Λ.map (fun S => (S.face,S.field)) {p : K13.Sphered × AuxiliaryField | p.2 ∈ N} = 0 := by
    rw [h.field, Measure.bind_apply mN mk.aemeasurable,
      lintegral_eq_zero_iff (f := fun v => fieldOf v {p | p.2 ∈ N}) ((Measure.measurable_coe mN).comp mk)]
    filter_upwards [a1] with e he
    have mp : Measurable fun w => K13.paintSample (K13.frame e.1.1) e.1 w :=
      (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := e.1))
    have mw : Measurable fun w => ((e,(K13.paintSample (K13.frame e.1.1) e.1 w).1) : K13.Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
    rw [P705.paintedKernel_apply] at he
    have h4 := ae_of_ae_map mp.aemeasurable he
    change K13.fieldPair (v e) _ = 0
    unfold K13.fieldPair
    rw [Measure.map_apply mw mN]
    exact measure_eq_zero_iff_ae_notMem.2 h4
  have h5 := measure_eq_zero_iff_ae_notMem.1 h2
  exact (ae_of_ae_map (face_meas.prodMk field_meas).aemeasurable h5).mono fun r hr => by by_contra hc; exact hr (hN hc)

theorem fieldOK_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h : IsScene Λ) : ∀ᵐ S ∂Λ, FieldOK S.field := by
  refine scene_field hC h6 h ?_
  filter_upwards [P231.ae_fair P201.U6_1a_new h6.1 h6.2.1, P208.selected_liftAtWall_of h6.1 h6.2.1 true, P208.selected_liftAtWall_of h6.1 h6.2.1 false] with J a b c
  refine ⟨a, fun p W hW => ?_⟩
  cases p
  · exact c W hW
  · exact b W hW

/-! ### One side -/

/-- What the place of the disks of one scene may read, without the fields. -/
abbrev Frame := ℝ × (Bool → S05.D) × (Bool → SideMap)
def frameOf (S : Scene) : Frame := (S.len,(fun b => (S.germ b).1),S.side)
theorem frame_meas : Measurable frameOf :=
  measurable_snd.fst.prodMk ((measurable_pi_iff.2 fun b => ((measurable_pi_apply b).comp measurable_snd.snd.fst).fst).prodMk measurable_snd.snd.snd)

/-- The field of the side b, with the tape of this side. -/
def fill (b : Bool) (p : Scene × Tapes) : Fld dWin × Tape := ((p.1.germ b).2,p.2 b)
theorem fill_meas (b : Bool) : Measurable (fill b) :=
  ((measurable_pi_apply b).comp measurable_fst.snd.snd.fst).snd.prodMk ((measurable_pi_apply b).comp measurable_snd)

instance level_prob : IsProbabilityMeasure (levelLaw 0) := by unfold S44.levelLaw; exact P231.gff_prob 0

/-- **Field and tape of a side are independent of the frame.** -/
theorem fill_law (h : IsScene Λ) (b : Bool) :
    (Λ.prod tapesLaw).map (fun p => (frameOf p.1,fill b p)) = (Λ.map frameOf).prod ((levelLaw 0).prod tapeLaw) := by
  have := h.prob
  have : IsProbabilityMeasure (Λ.map frameOf) := (Measure.isProbabilityMeasure_map_iff frame_meas.aemeasurable).2 inferInstance
  have mF : Measurable fun S : Scene => (frameOf S,fun b => (S.germ b).2) :=
    frame_meas.prodMk (measurable_pi_iff.2 fun b => ((measurable_pi_apply b).comp measurable_snd.snd.fst).snd)
  have p1 : MeasurePreserving (fun S : Scene => (frameOf S,fun b => (S.germ b).2)) Λ ((Λ.map frameOf).prod (Measure.pi fun _ : Bool => levelLaw 0)) := ⟨mF, h.free⟩
  have p2 := p1.prod (measurePreserving_eval (fun _ : Bool => tapeLaw) b)
  have p3 := ((MeasurePreserving.id (Λ.map frameOf)).prod (measurePreserving_eval (fun _ : Bool => levelLaw 0) b)).prod (MeasurePreserving.id tapeLaw)
  have p4 := measurePreserving_prodAssoc (Λ.map frameOf) (levelLaw 0) tapeLaw
  exact (p4.comp (p3.comp p2)).map_eq

/-- The disk of a side has its law. -/
theorem frame_disk (h : IsScene Λ) (b : Bool) : (Λ.map frameOf).map (fun x => (x.1,x.2.1 b)) = S48.mixedLength.prod (S05.K 2 1) := by
  have := h.prob
  have := P1361.mixedLength_prob
  have p1 := ((MeasurePreserving.id S48.mixedLength).prod (measurePreserving_eval (fun _ : Bool => S05.K 2 1) b)).map_eq
  have m1 : Measurable fun S : Scene => (S.len,fun b => (S.germ b).1) := frame_meas.fst.prodMk frame_meas.snd.fst
  have m2 : Measurable fun x : ℝ × (Bool → S05.D) => (x.1,x.2 b) := measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd)
  have m3 : Measurable fun x : Frame => (x.1,x.2.1 b) := measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd.fst)
  rw [Measure.map_map m3 frame_meas]
  refine Eq.trans ?_ p1
  rw [← h.disks]
  exact (Measure.map_map m2 m1).symm

/-- **The seed of a side.** -/
def seedAt (b : Bool) (p : Scene × Tapes) : P1854.Seed := (p.1.germ b,p.2 b)
theorem seedAt_meas (b : Bool) : Measurable (seedAt b) :=
  ((measurable_pi_apply b).comp measurable_fst.snd.snd.fst).prodMk ((measurable_pi_apply b).comp measurable_snd)

end CriticalFK.P1945
