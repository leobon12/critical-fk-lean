import CriticalFK.P616Sum
import CriticalFK.P49Radial
import CriticalFK.P52CylinderArea
import MoT.S03S2A
import MoT.S03F3M

/-! P616, the disk in the chart centred at the circle of its maximum: on `0 < |z| < e^T` (`T` the distance from the maximum to the circle) its
field is EXACTLY the field of the two-ended sphere with the same Bessel paths, the dilated lateral field and the same height, plus the harmonic function
`harm a (e^{-T} z)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P616
open MoT MoT.S03F1 MoT.S03S2 CriticalFK.S49

/-- `z ↦ e^{-T} z`. -/
def dil (T : ℝ) (z : ℂ) : ℂ := (Real.exp (-T) : ℂ) * z

theorem dil_ne (T : ℝ) : (Real.exp (-T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
theorem norm_dil (T : ℝ) (z : ℂ) : ‖dil T z‖ = Real.exp (-T) * ‖z‖ := by
  rw [dil, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
theorem log_dil (T : ℝ) {z : ℂ} (hz : z ≠ 0) : Real.log ‖dil T z‖ = Real.log ‖z‖ - T := by
  rw [norm_dil, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]; ring

theorem isOpen_core (K : ℝ) : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
theorem mem_core {K : ℝ} {z : ℂ} : z ∈ points (coreWin K) ↔ z ≠ 0 ∧ ‖z‖ < Real.exp K := by
  show z ∈ interior {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} ↔ _
  rw [(isOpen_core K).interior_eq]; rfl
theorem mem_del {z : ℂ} : z ∈ points deletedPlane ↔ z ≠ 0 := by
  show z ∈ interior (({0} : Set ℂ)ᶜ) ↔ _
  rw [isOpen_compl_singleton.interior_eq]; rfl
theorem core_le (K : ℝ) : coreWin K ≤ deletedPlane := fun _ hz => mem_del.2 (mem_core.1 hz).1

theorem dil_diff (T : ℝ) : Differentiable ℂ (dil T) := differentiable_id.const_mul _
theorem dil_inj (T : ℝ) : Function.Injective (dil T) := mul_right_injective₀ (dil_ne T)
theorem conf_top (T : ℝ) : Conf (dil T) ⊤ ⊤ := ⟨(dil_diff T).differentiableOn, (dil_inj T).injOn, fun _ _ => trivial⟩
theorem conf_core {K T : ℝ} (h : K ≤ T) : Conf (dil T) (coreWin K) pWin := by
  refine ⟨(dil_diff T).differentiableOn, (dil_inj T).injOn, fun z hz => ?_⟩
  obtain ⟨h0, h1⟩ := mem_core.1 hz
  refine P603.mem_p.2 ⟨norm_pos_iff.2 (mul_ne_zero (dil_ne T) h0), ?_⟩
  rw [norm_dil, ← lt_div_iff₀' (Real.exp_pos _), Real.exp_neg, one_div, inv_inv]
  exact h1.trans_le (Real.exp_le_exp.2 h)

theorem corr_dil (T z) : corr 2 (dil T) z = -(2 * T) := by
  have : deriv (dil T) z = (Real.exp (-T) : ℂ) := by
    have h := (hasDerivAt_id z).const_mul (Real.exp (-T) : ℂ)
    rw [mul_one] at h
    exact h.deriv
  rw [corr, this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
  unfold Q QuantumZipper.Qc; ring

/-- The lateral field in the chart centred at the maximum. -/
def dilY (T : ℝ) (Y : PlaneField) : PlaneField := S03F1.comp ⊤ (dil T) Y

theorem dilY_law (T : ℝ) : MeasurePreserving (dilY T) (gaussField ⊤ latC) (gaussField ⊤ latC) := by
  have h : IsGauss ⊤ latC (gaussField ⊤ latC) (dilY T) :=
    S03F3.comp_gauss (conf_top T) (fun z _ w _ h0 _ hzw => S03F3.latC_smul (dil_ne T) h0 hzw) (S03F3.gauss_self S03F3.exists_latC)
  exact ⟨S03F1.measurable_comp (conf_top T), h.map_eq⟩

abbrev Paths := S01.VectorPath × S01.VectorPath
/-- The radial part of the sphere in the charge 2, height included. -/
def radSph (w : Paths) (H : ℝ) (z : ℂ) : ℝ := H - deficit w (Real.log ‖z‖) - 2 * Real.log ‖z‖

theorem radSph_cont {w : Paths} (hw : Continuous (deficit w)) (H : ℝ) : ContinuousOn (radSph w H) (points deletedPlane) :=
  (continuousOn_const.sub (hw.comp_continuousOn P52.continuousOn_lognorm)).sub (continuousOn_const.mul P52.continuousOn_lognorm)

theorem twoEnded_eq {w : Paths} (hw : Continuous (deficit w)) (H : ℝ) (Y : PlaneField) :
    twoEndedAt (H, (w.1, w.2, Y)) = restrictField deletedPlane Y + regular deletedPlane (radSph w H) := by
  have c1 : ContinuousOn (fun z : ℂ => deficit w (Real.log ‖z‖)) (points deletedPlane) := hw.comp_continuousOn P52.continuousOn_lognorm
  have c2 : ContinuousOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) := continuousOn_const.mul P52.continuousOn_lognorm
  have c3 : ContinuousOn (fun _ : ℂ => H) (points deletedPlane) := continuousOn_const
  refine fext fun φ => ?_
  show restrictField deletedPlane Y φ - regular deletedPlane (fun z : ℂ => deficit w (Real.log ‖z‖)) φ + regular deletedPlane (fun _ => H) φ -
    regular deletedPlane (fun z : ℂ => 2 * Real.log ‖z‖) φ = restrictField deletedPlane Y φ + regular deletedPlane (radSph w H) φ
  rw [reg_apply (loc_cont c1), reg_apply (loc_cont c2), reg_apply (loc_cont c3), reg_apply (loc_cont (radSph_cont hw H))]
  have e : ∀ z, radSph w H z * φ z = H * φ z - deficit w (Real.log ‖z‖) * φ z - 2 * Real.log ‖z‖ * φ z := fun z => by unfold radSph; ring
  simp only [e]
  have i1 := integral_sub (f := fun z => H * φ z - deficit w (Real.log ‖z‖) * φ z) (g := fun z => 2 * Real.log ‖z‖ * φ z)
    ((int_test (loc_cont c3) φ).sub (int_test (loc_cont c1) φ)) (int_test (loc_cont c2) φ)
  have i2 := integral_sub (int_test (loc_cont c3) φ) (int_test (loc_cont c1) φ)
  rw [i1, i2]; ring

/-- **The centred disk.** -/
theorem centred {w : Paths} (hw : Continuous (deficit w)) {a : Mode → ℝ} (ha : Fine a) (l M : ℝ) (Y : PlaneField) {K : ℝ}
    (hK : K ≤ lastTime w M) :
    chg 2 (coreWin K) (dil (lastTime w M)) (polarDisk l (w, latSum (Y, a), M)) =
      restrictField (coreWin K) (twoEndedAt (edgeValue l (latSum (Y, a)) + M, (w.1, w.2, dilY (lastTime w M) Y))) +
        regular (coreWin K) fun z => harm a (dil (lastTime w M) z) := by
  set T := lastTime w M
  set H := edgeValue l (latSum (Y, a)) + M
  have hf := conf_core hK
  have sp : points pWin ⊆ points deletedPlane := fun u hu => mem_del.2 (P603.p_ne hu)
  have ch : ContinuousOn (harm a) (points pWin) := ha.cont.mono fun u hu => mem_ball_zero_iff.2 (P603.mem_p.1 hu).2
  have cl : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (points pWin) := P52.continuousOn_lognorm.mono sp
  let F : ℂ → ℝ := fun u => H - deficit w (Real.log ‖u‖ + T) - 2 * Real.log ‖u‖
  have cF : ContinuousOn F (points pWin) :=
    (continuousOn_const.sub (hw.comp_continuousOn (cl.add continuousOn_const))).sub (continuousOn_const.mul cl)
  have e1 : polarDisk l (w, latSum (Y, a), M) = restrictField pWin Y + regular pWin (harm a) + regular pWin F := rfl
  have e2 : chg 2 (coreWin K) (dil T) (restrictField pWin Y) = restrictField (coreWin K) (dilY T Y) + regular (coreWin K) fun _ => -(2 * T) := by
    rw [chg_rest 2 hf le_top, chg_eq 2 (conf_mono (conf_top T) le_top)]
    congr 1
    · exact (Lib.N21_2.restrictField_pullAdd (le_top : coreWin K ≤ ⊤) (conf_top T).diff (conf_top T).inj (conf_top T).maps continuousOn_const Y).symm
    · exact reg_congr fun z _ => corr_dil T z
  have cr := (radSph_cont hw H).mono (core_le K)
  have cF' : ContinuousOn (fun z => F (dil T z)) (points (coreWin K)) := cF.comp (dil_diff T).continuous.continuousOn hf.maps
  have e3 : regular (coreWin K) (radSph w H) = regular (coreWin K) (fun _ => -(2 * T)) + regular (coreWin K) fun z => F (dil T z) := by
    rw [← reg_add (loc_cont continuousOn_const) (loc_cont cF')]
    refine reg_congr fun z hz => ?_
    show radSph w H z = -(2 * T) + (H - deficit w (Real.log ‖dil T z‖ + T) - 2 * Real.log ‖dil T z‖)
    rw [log_dil T (mem_core.1 hz).1, sub_add_cancel, radSph]; ring
  rw [e1, chg_add 2 hf _ cF, chg_add 2 hf _ ch, e2, twoEnded_eq hw, rest_add (core_le K), rest_rest (core_le K) le_top,
    rest_reg (core_le K) (loc_cont (radSph_cont hw H)), e3]
  abel

end CriticalFK.P616
