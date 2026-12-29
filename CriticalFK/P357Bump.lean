import CriticalFK.P356Main
import CriticalFK.P356Decor
import QLE.EbMol

/-! U8.6c, preparation: a smooth bump replaces the circle average in the identity for the log mass.
The error is a centred square integrable function of the zoomed field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (TestC logCov)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P356

def bump0 : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def rho0 : ℂ → ℝ := bump0.normed volume

theorem rho0_zero {z : ℂ} (hz : 1 / 2 < ‖z‖) : rho0 z = 0 := by
  have h : z ∉ Function.support (bump0.normed volume) := by
    rw [bump0.support_normed_eq, Metric.mem_ball, dist_zero_right, not_lt]; exact hz.le
  exact Function.notMem_support.1 h

def rho : Test S16.unitWindow :=
  ⟨rho0, bump0.contDiff_normed, bump0.hasCompactSupport_normed, by
    show tsupport (bump0.normed volume) ⊆ points S16.unitWindow
    rw [bump0.tsupport_normed_eq, points_unit]
    exact Metric.closedBall_subset_ball (by show (1 / 2 : ℝ) < 1; norm_num)⟩

theorem rho_mass : ∫ z, rho z = 1 := bump0.integral_normed

/-- The bump at scale `η`. -/
def theta (η : ℝ) (z : ℂ) : ℝ := (η ^ 2)⁻¹ * rho0 (z / η)

theorem theta_mol {η : ℝ} (hη : 0 < η) : QLE.Eb.IsMol η (theta η) where
  smooth := contDiff_const.mul (bump0.contDiff_normed.comp (contDiff_id.div_const _))
  nonneg x := mul_nonneg (by positivity) (bump0.nonneg_normed _)
  zero x hx := by
    rw [theta, rho0_zero, mul_zero]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le, lt_div_iff₀ hη]
    linarith
  mass := by
    have h1 := LQGMetric.GFFInv.integral_comp_aff rho0 hη 0
    simp only [sub_zero] at h1
    simp only [theta]
    rw [integral_const_mul, h1, show ∫ z, rho0 z = 1 from rho_mass]
    field_simp

/-- The bump at scale `η` around `x`, as a test on the plane. -/
abbrev bmp (η : ℝ) (x : ℂ) : PlaneTest := QLE.Eb.sm ⊤ (theta η) x

theorem push_rho {η : ℝ} (hη : 0 < η) (x : ℂ) : push η x rho = bmp η x := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [push_apply hη, QLE.Eb.sm_apply (theta_mol hη) (subset_univ _)]
  rfl

def m0 : ℝ := S16.massCenter refLaw S16.unitMass

/-- The error as a function of the zoomed field. -/
def err (Y : Fld S16.unitWindow) : ℝ := (1 / 2 : ℝ) * Real.log (S16.unitMass Y) - m0 - Y rho

theorem reader_eq {η : ℝ} (hη : 0 < η) (x : ℂ) : ∀ᵐ h ∂S01.wholePlaneLaw,
    S16.logBallReader (S01.criticalChaos h) m0 η x =
      h (bmp η x) + err (S16.zoomReader h η x) := by
  have hP := P52.wholePlane_probability
  have hgood := (L2_2_proved ⊤ S01.wholePlaneLaw hP P52.wholePlane_localAC).1.2.1
  filter_upwards [mass_zoom hη x, hgood] with h h1 h2
  have hpos : 0 < S01.criticalChaos h (Metric.ball x (η / 4)) :=
    h2.2.2 _ Metric.isOpen_ball (fun _ _ => trivial) ⟨x, Metric.mem_ball_self (by positivity)⟩
  have hfin : S01.criticalChaos h (Metric.ball x (η / 4)) < ∞ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (h2.1.2 _ (isCompact_closedBall _ _) fun _ _ => trivial)
  have h3 : (S01.criticalChaos h (Metric.ball x (η / 4))).toReal =
      Real.exp (2 * (2 * Real.log η + quantumCircle h x η)) *
        S16.unitMass (S16.zoomReader h η x) := by
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, S16.unitMass]
  have h4 : 0 < S16.unitMass (S16.zoomReader h η x) := by
    have h5 := ENNReal.toReal_pos hpos.ne' hfin.ne
    rw [h3] at h5
    exact pos_of_mul_pos_right h5 (Real.exp_pos _).le
  rw [S16.logBallReader, h3, Real.log_mul (Real.exp_pos _).ne' h4.ne', Real.log_exp, err,
    zoom_eval hη, push_rho hη, rho_mass, one_div η, Real.log_inv]
  ring

theorem ref_eq {η : ℝ} (hη : 0 < η) (x : ℂ) :
    S01.wholePlaneLaw.map (fun h => S16.zoomReader h η x) = refLaw := zoomReader_law hη x

theorem eval_law (φ : Test S16.unitWindow) :
    ∃ v : ℝ≥0, refLaw.map (fun Y => Y φ) = gaussianReal 0 v := by
  have hP := P52.wholePlane_probability
  obtain ⟨N, hN⟩ := eventually_atTop.1 (approx_facts one_pos 0 φ)
  have hme : Measurable fun Y : Fld S16.unitWindow => Y φ := LQGMetric.measurable_distOn_apply φ
  obtain ⟨V, -, hV⟩ := LQGMetric.exists_gaussianReal_of_ae_tendsto (P := S01.wholePlaneLaw)
    (Y := fun n h => h (approx 1 0 φ (n + N))) (Z := fun h => S16.zoomReader h 1 0 φ)
    (fun n => (ev_meas _).aemeasurable)
    (hme.comp (measurable_zoomReader one_pos 0)).aemeasurable
    (fun n => P40.wholePlane_neutral_law _ (hN (n + N) (by omega)).1)
    ((approx_tendsto one_pos 0 φ).mono fun h hh => hh.comp (tendsto_add_atTop_nat N))
  refine ⟨V, ?_⟩
  rw [← ref_eq one_pos 0, Measure.map_map hme (measurable_zoomReader one_pos 0)]
  exact hV

theorem measurable_err : Measurable err :=
  (((measurable_unitMass.log).const_mul _).sub_const _).sub (LQGMetric.measurable_distOn_apply rho)

theorem eval_memLp : MemLp (fun Y : Fld S16.unitWindow => Y rho) 2 refLaw := by
  obtain ⟨v, hv⟩ := eval_law rho
  have h1 : MemLp id 2 (refLaw.map fun Y : Fld S16.unitWindow => Y rho) := by
    rw [hv]; exact_mod_cast memLp_id_gaussianReal 2
  exact h1.comp_of_map (LQGMetric.measurable_distOn_apply rho).aemeasurable

theorem log_memLp : MemLp (fun Y => Real.log (S16.unitMass Y)) 2 refLaw := by
  refine (memLp_two_iff_integrable_sq measurable_unitMass.log.aestronglyMeasurable).2 ?_
  simpa only [sq_abs] using U8_6b_of.2.2.2 2

theorem err_memLp : MemLp err 2 refLaw :=
  ((log_memLp.const_mul (1 / 2 : ℝ)).sub (memLp_const m0)).sub eval_memLp

theorem err_mean : ∫ Y, err Y ∂refLaw = 0 := by
  have h1 : ∫ Y : Fld S16.unitWindow, Y rho ∂refLaw = 0 := by
    obtain ⟨v, hv⟩ := eval_law rho
    have h2 := integral_id_gaussianReal (μ := 0) (v := v)
    rw [← hv] at h2
    exact (integral_map (LQGMetric.measurable_distOn_apply rho).aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable).symm.trans h2
  have i1 := (log_memLp.integrable one_le_two).const_mul (1 / 2 : ℝ)
  have i2 := eval_memLp.integrable one_le_two
  have h2 : ∫ Y, err Y ∂refLaw = (∫ Y, ((1 / 2 : ℝ) * Real.log (S16.unitMass Y) - m0) ∂refLaw) -
      ∫ Y : Fld S16.unitWindow, Y rho ∂refLaw := integral_sub (i1.sub (integrable_const _)) i2
  have h3 : ∫ Y, ((1 / 2 : ℝ) * Real.log (S16.unitMass Y) - m0) ∂refLaw =
      (∫ Y, (1 / 2 : ℝ) * Real.log (S16.unitMass Y) ∂refLaw) - ∫ _, m0 ∂refLaw :=
    integral_sub i1 (integrable_const _)
  rw [h2, h1, h3, integral_const_mul, integral_const, m0, S16.massCenter]
  simp

end CriticalFK.P357
