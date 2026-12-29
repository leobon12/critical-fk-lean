import CriticalFK.S16StatementsReconstruction
import CriticalFK.P46VInputs
import CriticalFK.P52Reference
import CriticalFK.P40PlaneBridge
import LQGMetric.Papers.DFGPS.L36UpperScale

/-! U8.6a, first half: the zoomed field is again the pinned whole-plane field, and the exact
scaling of the critical mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (affineComp circleAvg testAffinePull)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P356

theorem L2_2_proved : S01.L2_2 := P46.compact_chart_local_limits
theorem E2_2_proved : S01.E2_2 := P53.E2_2_of L2_2_proved

theorem points_unit : points S16.unitWindow = Metric.ball (0 : ℂ) 1 :=
  Metric.isOpen_ball.interior_eq

def aff (η : ℝ) (x z : ℂ) : ℂ := x + (η : ℂ) * z

theorem aff_inv {η : ℝ} (hη : 0 < η) (x w : ℂ) : aff η x ((w - x) / η) = w := by
  have : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  unfold aff; field_simp; ring

theorem inv_aff {η : ℝ} (hη : 0 < η) (x z : ℂ) : (aff η x z - x) / η = z := by
  have : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  unfold aff; field_simp; ring

theorem deriv_aff (η : ℝ) (x z : ℂ) : deriv (aff η x) z = η := by
  have : HasDerivAt (aff η x) ((η : ℂ) * 1) z := ((hasDerivAt_id z).const_mul _).const_add _
  rw [this.deriv, mul_one]

theorem continuous_aff (η : ℝ) (x : ℂ) : Continuous (aff η x) := by unfold aff; fun_prop

theorem aff_onto {η : ℝ} (hη : 0 < η) (x : ℂ) : MoT.ConfOnto (aff η x) ⊤ ⊤ := by
  refine ⟨(by unfold aff; fun_prop : Differentiable ℂ (aff η x)).differentiableOn,
    fun _ _ => trivial, fun a _ b _ h => ?_, fun w _ => ⟨(w - x) / η, trivial, aff_inv hη x w⟩⟩
  rw [← inv_aff hη x a, ← inv_aff hη x b, h]

theorem aff_conf {η : ℝ} (hη : 0 < η) (x : ℂ) (V : Window) : MoT.Conf (aff η x) V ⊤ :=
  ⟨(aff_onto hη x).1.mono fun _ _ => trivial, (aff_onto hη x).2.injOn.mono fun _ _ => trivial,
    fun _ _ => trivial⟩

/-- The composition with a real dilation and a translation, on every window. -/
theorem comp_aff {η : ℝ} (hη : 0 < η) (x : ℂ) (V : Window) (h : PlaneField) :
    MoT.S03F1.comp V (aff η x) h = restrictField V (affineComp η x h) := by
  have hc := aff_conf hη x V
  refine MoT.S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  rw [MoT.S03F1.restrict_eval le_top, LQGMetric.GFFInv.affineComp_apply]
  have h1 : ψ = (η ^ 2)⁻¹ • testAffinePull η x (asTest ⊤ φ) := by
    refine DFunLike.ext _ _ fun w => ?_
    show ψ w = (η ^ 2)⁻¹ * testAffinePull η x (asTest ⊤ φ) w
    rw [LQGMetric.testAffinePull_apply _ _ hη.ne', MoT.S03F1.asTest_apply le_top]
    by_cases hw : (w - x) / η ∈ points V
    · have h2 := hψ.val _ hw
      rw [aff_inv hη, deriv_aff, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
      rw [← h2]; field_simp
    · rw [MoT.S03F1.test_off φ hw, mul_zero]
      refine hψ.off w ?_
      rintro ⟨z, hz, rfl⟩
      exact hw (by rwa [inv_aff hη])
  unfold MoT.S03F1.comp
  rw [hψ.apply hc.diff hc.inj hc.maps continuousOn_const, h1, map_smul, smul_eq_mul]
  simp

theorem comp_aff_top {η : ℝ} (hη : 0 < η) (x : ℂ) (h : PlaneField) :
    MoT.S03F1.comp ⊤ (aff η x) h = affineComp η x h := by
  rw [comp_aff hη, P52.restrict_self]

theorem affineComp_shift {η : ℝ} (hη : 0 < η) (x : ℂ) (h : PlaneField) (c : ℝ) :
    affineComp η x (shift h c) = shift (affineComp η x h) c := by
  refine MoT.S03S2.fext fun φ => ?_
  have h1 := LQGMetric.GFFInv.integral_testAffinePull φ hη x
  have h2 : η ≠ 0 := hη.ne'
  rw [MoT.S03F1.shift_eval, LQGMetric.GFFInv.affineComp_apply, LQGMetric.GFFInv.affineComp_apply,
    MoT.S03F1.shift_eval, h1]
  field_simp

/-- The zoomed field on the whole plane. -/
def big (η : ℝ) (x : ℂ) (h : PlaneField) : PlaneField :=
  shift (affineComp η x h) (-quantumCircle h x η)

theorem zoomReader_eq {η : ℝ} (hη : 0 < η) (x : ℂ) (h : PlaneField) :
    S16.zoomReader h η x = restrictField S16.unitWindow (big η x h) := by
  unfold S16.zoomReader big
  rw [show (fun z => x + (η : ℂ) * z) = aff η x from rfl, comp_aff hη, affineComp_shift hη]

theorem measurable_quantumCircle (η : ℝ) (x : ℂ) :
    Measurable fun h : PlaneField => quantumCircle h x η := by
  have h1 : Measurable fun h : PlaneField => (h, ((x, η) : ℂ × ℝ)) :=
    measurable_id.prodMk measurable_const
  exact (Lib.N76_1Readings.measurable_quantumCircle (⊤ : Window)).comp h1

theorem measurable_big (η : ℝ) (x : ℂ) : Measurable (big η x) :=
  Lib.N25_2.measurable_shiftMap.comp
    ((LQGMetric.measurable_affineComp η x).prodMk (measurable_quantumCircle η x).neg)

theorem measurable_zoomReader {η : ℝ} (hη : 0 < η) (x : ℂ) :
    Measurable fun h : PlaneField => S16.zoomReader h η x := by
  simp only [zoomReader_eq hη x]
  exact (Lib.N2_3R.measurable_restrictField le_top).comp (measurable_big η x)

theorem big_law {η : ℝ} (hη : 0 < η) (x : ℂ) :
    S01.wholePlaneLaw.map (big η x) = S01.wholePlaneLaw := by
  have hn := LQGMetric.DFGPS.L36.isNormalizedWPGFF_rescale P40.wholePlaneLaw_normalized hη x
  have h1 := ((MoT.S03F1.gauss_circ_iff hn.1.measurable).2 hn).map_eq
  refine Eq.trans (Measure.map_congr ?_) h1
  filter_upwards [P40.plane_circle_eq_fixed x hη] with h hh
  refine MoT.S03S2.fext fun φ => ?_
  rw [big, hh, MoT.S03F1.shift_eval, LQGMetric.GFFInv.addConst_apply]
  simp only [id]
  rw [mul_comm]

theorem zoomReader_law {η : ℝ} (hη : 0 < η) (x : ℂ) :
    S01.wholePlaneLaw.map (fun h => S16.zoomReader h η x) =
      S01.wholePlaneLaw.map (restrictField S16.unitWindow) := by
  conv_rhs => rw [← big_law hη x]
  rw [Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) (measurable_big η x)]
  exact congrArg (fun f => S01.wholePlaneLaw.map f) (funext fun h => zoomReader_eq hη x h)

theorem shift_shift {U : Window} (h : Fld U) (a b : ℝ) : shift (shift h a) b = shift h (a + b) :=
  MoT.S03S2.fext fun φ => by simp only [MoT.S03F1.shift_eval]; ring

theorem chg_eq {η : ℝ} (hη : 0 < η) (x : ℂ) (h : PlaneField) :
    MoT.chg 2 ⊤ (aff η x) h = shift (big η x h) (2 * Real.log η + quantumCircle h x η) := by
  have h0 : ∀ z, MoT.corr 2 (aff η x) z = 2 * Real.log η := fun z => by
    rw [MoT.corr, deriv_aff, Complex.norm_real, Real.norm_of_nonneg hη.le]
    norm_num [MoT.Q, QuantumZipper.Qc]
  rw [MoT.S03S2.chg_eq 2 (aff_onto hη x).conf, comp_aff_top hη, big, shift_shift,
    show MoT.corr 2 (aff η x) = fun _ => 2 * Real.log η from funext h0]
  refine MoT.S03S2.fext fun φ => ?_
  rw [MoT.S03S2.add_app, MoT.S03F1.shift_eval, MoT.S03S2.reg_apply
    (MoT.S03S2.loc_cont continuousOn_const), integral_const_mul]
  ring

theorem aff_preimage {η : ℝ} (hη : 0 < η) (x : ℂ) :
    aff η x ⁻¹' Metric.ball x (η / 4) = Metric.ball 0 (1 / 4) := by
  ext z
  simp only [mem_preimage, mem_ball_iff_norm, aff, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hη.le, sub_zero]
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_left (by linarith : η * ‖z‖ < η * (1 / 4)) hη.le
  · nlinarith

/-- **Exact scaling of the critical mass**, for every centre and radius. -/
theorem mass_zoom {η : ℝ} (hη : 0 < η) (x : ℂ) : ∀ᵐ h ∂S01.wholePlaneLaw,
    S01.criticalChaos h (Metric.ball x (η / 4)) =
      ENNReal.ofReal (Real.exp (2 * (2 * Real.log η + quantumCircle h x η))) *
        S01.criticalChaos (S16.zoomReader h η x) (Metric.ball (0 : ℂ) (1 / 4)) := by
  have hp := P52.wholePlane_probability
  have h1 := E2_2_proved ⊤ ⊤ S01.wholePlaneLaw hp P52.wholePlane_localAC _ (aff_onto hη x)
  have h2 := ((L2_2_proved ⊤ S01.wholePlaneLaw hp P52.wholePlane_localAC).2.1
    S16.unitWindow le_top).2
  rw [← big_law hη x] at h2
  filter_upwards [h1, ae_of_ae_map (measurable_big η x).aemeasurable h2] with h h1 h2
  rw [← h1, Measure.map_apply (continuous_aff η x).measurable measurableSet_ball,
    aff_preimage hη, chg_eq hη, P53.criticalChaos_shift, zoomReader_eq hη, h2,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball, points_unit,
    inter_eq_left.2 (Metric.ball_subset_ball (by norm_num))]

end CriticalFK.P356
