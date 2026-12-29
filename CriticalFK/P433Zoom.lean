import CriticalFK.P433Couple
import CriticalFK.P433Comp
import CriticalFK.P283Shape
import MoT.S24N15AA

/-! P433, part I: the tagged field in the chart of its maximum near the tag is the shape of a bead of weight 2 plus a function which
is small near the tag. For every weight `a` of the outer marks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A MoT.S24BRB
open MoT.S24N15A (GoodMax unlin)
open MoT.S04L4 (dil)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433
open CriticalFK.P283 (hl)

/-- The harmless function at the tag. -/
def ep (a η : ℝ) (z : ℂ) : ℝ := -((a + dDr η) * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖)

theorem cont_ep (a η : ℝ) : ContinuousOn (ep a η) (Metric.ball 0 1) := by
  unfold ep
  refine (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z hz => ?_)).neg
  exact norm_ne_zero_iff.2 (S24N15A.one_ne (mem_ball_zero_iff.1 hz))

theorem ep_zero (a η : ℝ) : ep a η 0 = 0 := by simp [ep]

theorem dDr_eq {η : ℝ} (hη : η ≠ 0) : dDr η = 2 / η - η / 2 := by unfold dDr wedgeDrift; field_simp

/-- The mean of the tagged field about the tag. -/
theorem mean_tag {η : ℝ} (hη : η ≠ 0) (a : ℝ) {z : ℂ} (hz : z ∈ points halfUnit) :
    tagMean η a 1 (affChart 1 (Real.exp 1) z) = (η - a - dDr η) - η * Real.log ‖z‖ + ep a η z := by
  obtain ⟨h1, h2⟩ := S11ZA.mem_ballWin.1 hz
  have hE := Real.exp_pos 1
  have e1 : affChart 1 (Real.exp 1) z = (Real.exp 1 : ℝ) * (1 + (Real.exp (-1) : ℝ) * z) := by
    have : ((Real.exp 1 : ℝ) : ℂ) * (Real.exp (-1) : ℝ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    unfold affChart
    rw [mul_add, ← mul_assoc, this, Complex.ofReal_one]; ring
  have e2 : affChart 1 (Real.exp 1) z - (Real.exp 1 : ℝ) = z := by simp [affChart]
  have hn : 1 + ((Real.exp (-1) : ℝ) : ℂ) * z ≠ 0 := by
    have := S24N15A.one_ne h1
    exact this
  have e3 : Real.log ‖affChart 1 (Real.exp 1) z‖ = 1 + Real.log ‖1 + ((Real.exp (-1) : ℝ) : ℂ) * z‖ := by
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le, Real.log_mul hE.ne' (norm_ne_zero_iff.2 hn), Real.log_exp]
  have e4 : 0 < Real.log ‖affChart 1 (Real.exp 1) z‖ := by
    refine Real.log_pos ?_
    have h3 := norm_sub_norm_le ((Real.exp 1 : ℝ) : ℂ) (affChart 1 (Real.exp 1) z)
    rw [Complex.norm_real, Real.norm_of_nonneg hE.le, norm_sub_rev, e2] at h3
    linarith [e_big]
  unfold tagMean ep
  rw [e2, abs_of_pos e4, max_eq_left e4.le, max_eq_left zero_le_one, e3]
  have hQ : Q η = 2 / η + η / 2 := rfl
  rw [hQ, dDr_eq hη]
  ring

/-- The field of the bead at height `m`. -/
def bd (d η m : ℝ) (b : TwoSided) (Y : HField) : HField := shift (hl d η (b, Y)) m

theorem bd_rad {d η m : ℝ} {b : TwoSided} (hb : Continuous (hat 2 d b)) (Y : HField) :
    bd d η m b Y = radField η (fun x => m + hat 2 d b x) Y := by
  have c1 : ContinuousOn (fun z : ℂ => hat 2 d b (Real.log ‖z‖) - Q η * Real.log ‖z‖) (points hWin) :=
    (hb.comp_continuousOn (S24N15A.cont_lg le_rfl)).sub (continuousOn_const.mul (S24N15A.cont_lg le_rfl))
  have c2 : ContinuousOn (fun _ : ℂ => m) (points hWin) := continuousOn_const
  unfold bd hl radField shift
  rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont c1) (S03S2.loc_cont c2)]
  congr 1
  exact S03S2.reg_congr fun z _ => by ring

/-- **The chart of the maximum.** -/
theorem zoom_tag {η : ℝ} (hη : η ≠ 0) (a : ℝ) {k Y Y₁ : HField} {A : ℝ} {w p : MoT.HalfPath} {M : ℝ} {b : TwoSided} {g : ℂ → ℝ}
    (hk : nearFld η k = restrictField halfUnit Y + regular halfUnit fun z =>
      √2 * w (-Real.log ‖z‖).toNNReal + A + tagMean η a 1 (affChart 1 (Real.exp 1) z))
    (hp : GoodMax (dDr η) p M b) (hw : w = unlin (dDr η) p) (hg : ContinuousOn g (Metric.ball 0 1))
    (hY : restrictField halfUnit Y = restrictField halfUnit Y₁ + regular halfUnit g) :
    zoomFld η (maxTime (dDr η) b M) k =
      restrictField (WL (maxTime (dDr η) b M)) (bd (dDr η) η (M + A + (η - a - dDr η)) b (dil hWin (-maxTime (dDr η) b M) Y₁)) +
        regular (WL (maxTime (dDr η) b M)) fun z => ep a η ((Real.exp (-maxTime (dDr η) b M) : ℂ) * z) +
          g ((Real.exp (-maxTime (dDr η) b M) : ℂ) * z) := by
  set L := maxTime (dDr η) b M
  set c := η - a - dDr η
  have hX' : Continuous fun x => M + A + c + hat 2 (dDr η) b x := continuous_const.add hp.cont
  have hX : Continuous fun x => M + A + c + hat 2 (dDr η) b (x + L) := continuous_const.add (hp.cont.comp (continuous_id.add continuous_const))
  have cl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points halfUnit) := S24N15A.cont_lg half_le
  have cE : ContinuousOn (fun z => ep a η z + g z) (points halfUnit) := ((cont_ep a η).add hg).mono half_ball
  have cW : ContinuousOn (fun z : ℂ => √2 * w (-Real.log ‖z‖).toNNReal + A + tagMean η a 1 (affChart 1 (Real.exp 1) z)) (points halfUnit) := by
    have h1 : ContinuousOn (fun z : ℂ => √2 * w (-Real.log ‖z‖).toNNReal) (points halfUnit) :=
      ((by fun_prop : Continuous fun x : ℝ => √2 * w (-x).toNNReal)).comp_continuousOn cl
    exact (h1.add continuousOn_const).add
      (((cont_tagMean η a 1).comp (conf1 _).diff.continuousOn (conf1 _).maps).mono half_le)
  have hk' : nearFld η k = restrictField halfUnit Y₁ + regular halfUnit fun z =>
      (M + A + c + hat 2 (dDr η) b (Real.log ‖z‖ + L)) - Q η * Real.log ‖z‖ + (ep a η z + g z) := by
    rw [hk, hY, add_assoc, ← S03S2.reg_add (S03S2.loc_cont (hg.mono half_ball)) (S03S2.loc_cont cW)]
    refine congrArg _ (S03S2.reg_congr fun z hz => ?_)
    have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (S11ZA.mem_ballWin.1 hz).1.le
    have e1 : √2 * w (-Real.log ‖z‖).toNNReal = M + hat 2 (dDr η) b (Real.log ‖z‖ + L) - dDr η * Real.log ‖z‖ := by
      have h2 : √2 * w (-Real.log ‖z‖).toNNReal = p (-Real.log ‖z‖).toNNReal + dDr η * ((-Real.log ‖z‖).toNNReal : ℝ) := by
        rw [hw]
        show √2 * ((√2)⁻¹ * (p _ + dDr η * _)) = _
        rw [mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos)]
      rw [h2, hp.path, Real.coe_toNNReal _ (by linarith)]
      rw [show L - -Real.log ‖z‖ = Real.log ‖z‖ + L by ring]; ring
    have hQ : Q η = dDr η + η := by rw [dDr_eq hη]; show 2 / η + η / 2 = _; ring
    have hc : c = η - a - dDr η := rfl
    rw [e1, mean_tag hη a hz, hQ, hc]
    ring
  have h := S24N15A.zoom_eq (γ := η) (X := fun x => M + A + c + hat 2 (dDr η) b (x + L)) (X' := fun x => M + A + c + hat 2 (dDr η) b x)
    cE hX hX' hk' (L := L) fun x _ => by simp
  rw [bd_rad hp.cont]
  exact h

end CriticalFK.P433
