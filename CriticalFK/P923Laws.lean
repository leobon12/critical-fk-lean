import CriticalFK.P923Chart

/-! P923: the ordinary field and the auxiliary field, from plane fields with their root at `x`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P923
open MoT.S03F1 MoT.S11ZG MoT.Anc S10 P555

/-! ### The ordinary pair -/

theorem free_mv (x : ℂ) : IsFree ⊤ kerC S01.wholePlaneLaw (mv x) := by
  refine comp_free (conf_tr x) (ker_kerC ⊤) (a := fun _ => 0) continuousOn_const (fun z _ w _ _ => ?_)
    P54.wholePlane_free
  simp only [kerC, tr, sub_sub_sub_cancel_right, add_zero]

/-- The pinned field, from the field with its root at `x`. -/
theorem pinned_mv (x : ℂ) :
    S01.pinnedReference ⊤ (unitTest ⊤) =
      S01.wholePlaneLaw.map (fun h => S01.pin (unitTest ⊤) (mv x h)) := by
  have hρ : (∫ z, unitTest ⊤ z) = 1 := Lib.N25_2Pin.mass_unitTest (V := ⊤) ⟨0, trivial⟩
  rw [P54.pinnedReference_eq_gauss ⊤ _ hρ]
  exact (free_pin_smooth_aux (ker_kerC ⊤) _ hρ (free_mv x)).map_eq.symm

theorem height_null (x : ℂ) {F : Set PlaneField} (hF : MeasurableSet F)
    (h : ∀ᵐ k ∂S01.wholePlaneLaw, ∀ᵐ c : ℝ, shift (mv x k) c ∉ F) :
    S15.ordinaryHeightLaw ⊤ (unitTest ⊤) F = 0 := by
  have hp : Measurable fun h => S01.pin (unitTest ⊤) (mv x h) := (P40.measurable_pin _).comp (measurable_mv x)
  rw [P35.ordinary_free _ hF, pinned_mv x]
  refine (ae_map_iff hp.aemeasurable (P35.measurableSet_freeNull hF)).2 ?_
  exact h.mono fun k hk => (P35.pin_absorb _ F _).2 hk

theorem aux_eq (x : ℂ) : auxiliaryLaw.map (localField ⊤) =
    (S01.wholePlaneLaw.prod phaseLaw).map
      (fun p => reduceField commonPeriod (shift (mv x p.1) (commonPeriod * p.2))) := by
  have hW : IsProbabilityMeasure S01.wholePlaneLaw := P53.wholePlane_probability
  have e1 : (localField ⊤ : AuxiliaryField → _) = id := by
    funext J
    have hr := Lib.N21_2Fin.reduce_rep commonPeriod_pos J
    have h2 : restrictField ⊤ J.rep = J.rep := MoT.S03S2.fext fun φ => by
      rw [restrict_eval le_rfl]
      congr 1
      exact DFunLike.ext _ _ fun z => asTest_apply le_rfl φ z
    change reduceField commonPeriod (restrictField ⊤ J.rep) = J
    rw [h2, hr]
  rw [e1, Measure.map_id]
  refine (Lib.N25_2.wpField_eq_model ((free_plane_iff_aux (measurable_mv x)).1 (free_mv x))
    commonPeriod_pos).trans ?_
  congr 1
  funext p
  refine congrArg (reduceField commonPeriod) (MoT.S03S2.fext fun φ => ?_)
  exact (LQGMetric.GFFInv.addConst_apply _ _ _).trans (by rw [P50.shift_apply]; congr 1; exact mul_comm _ _)

theorem ordinary_probability : IsProbabilityMeasure ordinaryReference := by
  have hW : IsProbabilityMeasure S01.wholePlaneLaw := P53.wholePlane_probability
  have h1 : IsProbabilityMeasure (S01.pinnedReference ⊤ (unitTest ⊤)) :=
    (Measure.isProbabilityMeasure_map_iff (P40.measurable_pin_restrict le_top _).aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure (S15.ordinaryHeightLaw ⊤ (unitTest ⊤)) :=
    (Measure.isProbabilityMeasure_map_iff (Lib.N25_2.measurable_shiftMap (V := ⊤)).aemeasurable).2 inferInstance
  have h3 : IsProbabilityMeasure (auxiliaryLaw.map (localField ⊤)) :=
    (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part ⊤).aemeasurable).2 inferInstance
  unfold ordinaryReference S15.ordinaryPairLaw
  infer_instance

end CriticalFK.P923
