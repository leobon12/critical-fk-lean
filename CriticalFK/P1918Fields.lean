import CriticalFK.P1914Place
import CriticalFK.P1917Chart
import CriticalFK.P1747Ring

/-! P1918: in the chart z + a w, with a free disk, the real field on `wide` and the whole auxiliary field have no null sets
which are new for the plain pair (`moved_ac`). Pattern of the real field: `P1747.ring_ac`, for any affine map. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1918
open S01 S15 I01 P567 P1874 MoT.S03S2
open P1604 (real ac_real real_ac)
open P1914 (go go_dist go_back back_go)

/-- The image of ball 10 8. -/
def large (z a : ℂ) : Window := diskWindow (z + a * 10) (8 * ‖a‖)

theorem go_ball {z a : ℂ} (ha : a ≠ 0) (r : ℝ) (w : ℂ) : go z a w ∈ Metric.ball (z + a * 10) (r * ‖a‖) ↔ w ∈ Metric.ball 10 r := by
  rw [Metric.mem_ball, Metric.mem_ball, go_dist, mul_comm]
  exact mul_lt_mul_iff_left₀ (norm_pos_iff.2 ha)

theorem go_onto {z a : ℂ} (ha : a ≠ 0) {A B : Window} (h : ∀ w, w ∈ points A ↔ go z a w ∈ points B) : MoT.ConfOnto (go z a) A B :=
  ⟨by unfold go; fun_prop, fun w hw => (h w).1 hw, fun _ _ _ _ e => mul_left_cancel₀ ha (add_left_cancel e),
    fun w hw => ⟨_, (h _).2 (by rw [show go z a _ = w from go_back ha w]; exact hw), go_back ha w⟩⟩

theorem large_onto {z a : ℂ} (ha : a ≠ 0) : MoT.ConfOnto (go z a) wide (large z a) := go_onto ha fun w => (go_ball ha 8 w).symm

theorem wide_closure : closure (points wide) ⊆ Metric.closedBall 10 8 := Metric.closure_ball_subset_closedBall

theorem wide_ne : (points wide).Nonempty := ⟨10, Metric.mem_ball_self (by norm_num)⟩

theorem large_closure {z a : ℂ} (ha : a ≠ 0) : closure (points (large z a)) ⊆ (fun w : ℂ => z + a * w) '' Metric.closedBall 10 8 := by
  refine Metric.closure_ball_subset_closedBall.trans fun v hv => ⟨_, ?_, go_back ha v⟩
  rw [← go_back ha v, Metric.mem_closedBall, go_dist, mul_comm] at hv
  exact le_of_mul_le_mul_right hv (norm_pos_iff.2 ha)

theorem free_closure {V : Window} {K : Set ℂ} (hK : MarkFree K) (h : closure (points V) ⊆ K) : MarkFree (closure (points V)) :=
  ⟨hK.1.of_isClosed_subset isClosed_closure h, fun h0 => hK.2.1 (h h0), fun h1 => hK.2.2 (h h1)⟩

/-- **The real field, moved.** -/
theorem real_moved {z a : ℂ} (ha : a ≠ 0) (h : FreeDisk z a 10 8) (c : ℝ) :
    real.map (fun k : PlaneField => restrictField wide (shift (MoT.S03F1.comp ⊤ (go z a) k) c)) ≪ real.map (restrictField wide) := by
  have hn := norm_pos_iff.2 ha
  have hc : MoT.Conf (go z a) wide (large z a) := (large_onto ha).conf
  have hT : MoT.Conf (go z a) ⊤ ⊤ := P1917.conf_affine z ha
  have f1 := free_closure h.1 wide_closure
  have f2 := free_closure h.2 (large_closure ha)
  have ne2 : (points (large z a)).Nonempty := ⟨_, Metric.mem_ball_self (by positivity)⟩
  have hσ : (∫ w, unitTest wide w) = 1 := Lib.N25_2Pin.mass_unitTest wide_ne
  have hτ : (∫ w, unitTest (large z a) w) = 1 := Lib.N25_2Pin.mass_unitTest ne2
  have mT : Measurable fun k : Fld (large z a) => shift (MoT.S03F1.comp wide (go z a) k) c :=
    Lib.N25_2.measurable_shiftMap.comp ((MoT.S03F1.measurable_comp hc).prodMk measurable_const)
  have mR : Measurable (restrictField (U := ⊤) (large z a)) := Lib.N2_3R.measurable_restrictField le_top
  have e : (fun k : PlaneField => restrictField wide (shift (MoT.S03F1.comp ⊤ (go z a) k) c)) =
      (fun k => shift (MoT.S03F1.comp wide (go z a) k) c) ∘ restrictField (large z a) := by
    funext k
    change _ = shift (MoT.S03F1.comp wide (go z a) (restrictField (large z a) k)) c
    rw [comp_rest hc le_top, P02.restrictField_shift_general le_top, P53.rest_comp hT le_top]
  refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
  rw [e, ← Measure.map_map mT mR, Measure.map_apply mT hF]
  refine real_ac (unitTest (large z a)) f2.1 (P1604.markfree_sampled f2) ne2 hτ ?_
  have h2 := (P35.ordinary_free _ hF).1 (ac_real (unitTest wide) f1.1 (P1604.markfree_sampled f1) wide_ne hσ h0)
  have h3 := P53.reference_comp_ac (D := diskWindow 10 9) (E := diskWindow (z + a * 10) (9 * ‖a‖)) (f := go z a)
    (go_onto ha fun w => (go_ball ha 9 w).symm) (P53.disk_greenian 10 (by norm_num)) (P53.disk_greenian _ (by positivity))
    ⟨f1.1, wide_closure.trans (Metric.closedBall_subset_ball (by norm_num))⟩
    ⟨f2.1, Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
    wide_ne (large_onto ha) (unitTest (large z a)) hτ (unitTest wide) hσ
  have h4 := ae_of_ae_map ((P50.measurable_pin _).comp (MoT.S03F1.measurable_comp hc)).aemeasurable (h3.ae_le h2)
  refine (P35.ordinary_free _ (mT hF)).2 (h4.mono fun k hk => ?_)
  have h5 : ∀ᵐ s : ℝ, shift (MoT.S03F1.comp wide (go z a) k) s ∉ F := (P35.pin_absorb _ _ _).1 hk
  have h6 := (P35.ae_add_iff c (p := fun s => shift (MoT.S03F1.comp wide (go z a) k) s ∉ F)).2 h5
  refine h6.mono fun s hs hsF => hs ?_
  change shift (MoT.S03F1.comp wide (go z a) (shift k s)) c ∈ F at hsF
  rw [P53.comp_shift hc, P356.shift_shift] at hsF
  first | exact hsF | (rw [add_comm]; exact hsF)

/-- What is read on `wide`: the real field there, and the whole auxiliary field. -/
abbrev Big := Fld wide × S10.AuxiliaryField
def big (F : FieldPair) : Big := (restrictField wide F.1, F.2)

theorem big_measurable : Measurable big := ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk measurable_snd

theorem moved_ac {z a : ℂ} (ha : a ≠ 0) (h : FreeDisk z a 10 8) :
    (real.prod S10.auxiliaryLaw).map (fun F => big (zoomFields z a 0 F)) ≪ (real.prod S10.auxiliaryLaw).map big := by
  have hT : MoT.Conf (go z a) ⊤ ⊤ := P1917.conf_affine z ha
  have mR : Measurable (restrictField (U := ⊤) wide) := Lib.N2_3R.measurable_restrictField le_top
  have m1 : Measurable fun k : PlaneField => restrictField wide (shift (MoT.S03F1.comp ⊤ (go z a) k) (2 * Real.log ‖a‖ + 0)) :=
    mR.comp (Lib.N25_2.measurable_shiftMap.comp ((MoT.S03F1.measurable_comp hT).prodMk measurable_const))
  obtain ⟨m2, l2⟩ := P705.affine_field z ha
  have e1 : (fun F : FieldPair => big (zoomFields z a 0 F)) = Prod.map
      (fun k : PlaneField => restrictField wide (shift (MoT.S03F1.comp ⊤ (go z a) k) (2 * Real.log ‖a‖ + 0)))
      (fun J : S10.AuxiliaryField => (S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ J) : S10.AuxiliaryField)) := rfl
  have e2 : big = Prod.map (restrictField wide) id := rfl
  rw [e1, e2, ← Measure.map_prod_map _ _ m1 m2, ← Measure.map_prod_map _ _ mR measurable_id, l2, Measure.map_id]
  exact (real_moved ha h _).prod Measure.AbsolutelyContinuous.rfl

/-- The same for the fields of an ordinary extraction. -/
theorem law_ac (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) (hB : P705.BothColours) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {z a : ℂ} (ha : a ≠ 0) (h : FreeDisk z a 10 8)
    (mz : Measurable fun F : FieldPair => zoomFields z a 0 F) :
    (fieldLaw x).map (fun F => big (zoomFields z a 0 F)) ≪ (fieldLaw x).map big := by
  obtain ⟨h1, h2⟩ := P1451.ordinary_class hC hU hB hx
  exact ((h1.map (big_measurable.comp mz)).trans (moved_ac ha h)).trans (h2.map big_measurable)

end CriticalFK.P1918
#print axioms CriticalFK.P1918.law_ac
