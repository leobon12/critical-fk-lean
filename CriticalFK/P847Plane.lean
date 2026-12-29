import CriticalFK.P08Corrections
import CriticalFK.P08StripStationarity
import CriticalFK.P619AreaLow
import CriticalFK.P93Prob

/-! P847: comparison of the middle of a small disk in the strip `[-3,-2]` for three fields: zero boundary values, whole plane, lateral. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.Anc (ballW)
open MoT.S03A9A MoT.Sk03
open scoped ENNReal NNReal
namespace CriticalFK.P847
open S01

/-- `X ≥ c Y` for negative powers. -/
theorem neg_split {X Y c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) (h : c * Y ≤ X) {q : ℝ} (hq : 0 < q) :
    X ^ (-q) ≤ c⁻¹ ^ (2 * q) + Y ^ (-(2 * q)) := by
  refine (neg_antitone hq h).trans ?_
  rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow, ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  refine (P93.mul_rpow_le hq.le _ _).trans (le_of_eq ?_)
  rw [ENNReal.rpow_neg, ENNReal.inv_rpow Y]

/-- A continuous function which is at least `-A` costs `exp (-2 A)`. -/
theorem weyl_low {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {T : Fld U} (H : AreaGood γ T) {f : ℂ → ℝ} (hf : ContinuousOn f (points U))
    {S : Set ℂ} (hS : MeasurableSet S) {A : ℝ} (hA : ∀ w ∈ S, |f w| ≤ A) :
    ENNReal.ofReal (Real.exp (-(2 * A))) * normalizedChaos γ T S ≤ normalizedChaos γ (T + regular U f) S := by
  change _ * ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ T S) ≤ (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ (T + regular U f) S
  rw [(S03A2M.area_add hγ H hf).2, mul_left_comm]
  refine mul_le_mul_right (dens_ge hS fun w hw => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  have h1 : γ * |f w| ≤ 2 * A := mul_le_mul hγ.2.le (hA w hw) (abs_nonneg _) two_pos.le
  nlinarith [neg_abs_le (f w), hγ.1]

/-- Centre and radius of a disk in the strip. -/
def z₀ : ℂ := ((9 / 100 : ℝ) : ℂ)
def r₀ : ℝ := 4 / 100

theorem r₀_pos : 0 < r₀ := by norm_num [r₀]

theorem norm_z₀ : ‖z₀‖ = 9 / 100 := by rw [z₀, Complex.norm_real]; norm_num

theorem ball_norm {t : ℝ} {u : ℂ} (hu : u ∈ Metric.ball z₀ t) : 9 / 100 - t < ‖u‖ ∧ ‖u‖ < 9 / 100 + t := by
  have h1 : ‖u - z₀‖ < t := by simpa [dist_eq_norm] using hu
  have h2 := norm_sub_norm_le u z₀
  have h3 := norm_sub_norm_le z₀ u
  rw [norm_sub_rev] at h3
  rw [norm_z₀] at h2 h3
  exact ⟨by linarith, by linarith⟩

theorem half_band : Metric.ball z₀ (r₀ / 2) ⊆ Anc.band (-3) := fun u hu => by
  obtain ⟨h1, h2⟩ := ball_norm hu
  norm_num [r₀] at h1 h2
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have a3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have a2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  constructor
  · have h3 : (100 / 7 : ℝ) ≤ Real.exp 3 := by
      rw [a3]; calc (100 / 7 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [Real.exp_neg]
    calc (Real.exp 3)⁻¹ ≤ (100 / 7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
      _ ≤ ‖u‖ := by norm_num; linarith
  · have h3 : Real.exp 2 ≤ 100 / 11 := by
      rw [a2]; calc Real.exp 1 ^ 2 ≤ 2.72 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
        _ ≤ _ := by norm_num
    rw [show (-3 + 1 : ℝ) = -2 by norm_num, Real.exp_neg]
    calc ‖u‖ ≤ (100 / 11 : ℝ)⁻¹ := by norm_num; linarith
      _ ≤ _ := inv_anti₀ (Real.exp_pos _) h3

theorem ball_del : ballW z₀ r₀ ≤ deletedPlane := fun u hu => by
  have h : u ∈ points deletedPlane := by
    rw [S03A6B.points_del]
    have h1 := (ball_norm (t := r₀) hu).1
    refine norm_pos_iff.1 (lt_trans ?_ h1)
    norm_num [r₀]
  exact h

theorem ball_circle : Disjoint (Metric.ball z₀ r₀) (Metric.sphere 0 1) := Set.disjoint_left.2 fun u hu hs => by
  have h1 := (ball_norm hu).2
  rw [mem_sphere_zero_iff_norm.1 hs] at h1
  norm_num [r₀] at h1

/-- The lateral mass of the strip against the mass of the disk for the field with the radial part. -/
theorem strip_ge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (X : C(ℝ, ℝ)) (hX : LocallyIntegrable (fun u : ℂ => X (Real.log ‖u‖)))
    (hL : AreaGood γ (restrictField deletedPlane (h - S03F3.radFld ⊤ X))) :
    normalizedChaos γ (restrictField (ballW z₀ r₀) h) (Metric.ball z₀ (r₀ / 2)) ≤
      P08.radialEnvelope X * F12.normalizedStripMass γ (-3) (h - S03F3.radFld ⊤ X) := by
  have hb : MeasurableSet (Metric.ball z₀ (r₀ / 2)) := measurableSet_ball
  have hbW : Metric.ball z₀ (r₀ / 2) ⊆ points (ballW z₀ r₀) := Metric.ball_subset_ball (by linarith [r₀_pos])
  have hl : ContinuousOn (S03A6B.lg γ) (points deletedPlane) := S03A6B.lg_cont S03A6B.del_ne0
  have hlW : ContinuousOn (S03A6B.lg γ) (points (ballW z₀ r₀)) := hl.mono ball_del
  have hxW : ContinuousOn (fun u : ℂ => X (Real.log ‖u‖)) (points (ballW z₀ r₀)) :=
    X.continuous.comp_continuousOn (ContinuousOn.log continuous_norm.continuousOn fun u hu => norm_ne_zero_iff.2 (by
      have h1 : u ∈ points deletedPlane := ball_del hu
      rw [S03A6B.points_del] at h1; exact h1))
  have hnW : ContinuousOn (fun u => -S03A6B.lg γ u) (points (ballW z₀ r₀)) := hlW.neg
  have hsW : ContinuousOn (fun u : ℂ => X (Real.log ‖u‖) + -S03A6B.lg γ u) (points (ballW z₀ r₀)) := hxW.add hnW
  have HL := (S03A2M.area_add hγ hL hl).1
  rw [← S03A6B.latField_eq] at HL
  have HW := (S03A4.area_chart hγ HL (S03S2.conf_incl ball_del)).1
  rw [S03S2.chg_incl γ ball_del] at HW
  have e : restrictField (ballW z₀ r₀) h = restrictField (ballW z₀ r₀) (Anc.latField γ (restrictField deletedPlane (h - S03F3.radFld ⊤ X))) +
      regular (ballW z₀ r₀) (fun u => X (Real.log ‖u‖) + -S03A6B.lg γ u) := by
    rw [S03A6B.latField_eq, S03S2.rest_add ball_del, S03S2.rest_reg ball_del (S03S2.loc_cont hl), S03S2.rest_rest ball_del le_top,
      P08.restrict_sub le_top, S03F3.radFld, S03S2.rest_reg le_top (hX.locallyIntegrableOn _),
      S03S2.reg_add (g := fun u => -S03A6B.lg γ u) (S03S2.loc_cont hxW) (S03S2.loc_cont hnW), S03S2.reg_neg (S03S2.loc_cont hlW)]
    abel
  rw [e]
  change (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ _ _ ≤ _
  rw [(S03A2M.area_add hγ HW hsW).2, F12.normalizedStripMass, planeArea, P08.restrict_lateral, ENNReal.div_eq_inv_mul,
    mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine (S03A6B.dens_le (c := P08.radialEnvelope X) hb fun u hu => ?_).trans (mul_le_mul_right ?_ _)
  · have hu' := P08.band_log (half_band hu)
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (P08.le_radialEnvelope X (t := Real.log ‖u‖) ⟨hu'.1, by linarith [hu'.2]⟩)
    have h1 : γ * X (Real.log ‖u‖) ≤ 2 * |X (Real.log ‖u‖)| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hγ.1.le).trans (mul_le_mul_of_nonneg_right hγ.2.le (abs_nonneg _))
    have h2 : 0 ≤ γ * S03A6B.lg γ u := by
      have := mul_nonneg (P08.gamma_charge hγ).1 (show 0 ≤ -Real.log ‖u‖ by linarith [hu'.2])
      unfold S03A6B.lg; linarith
    linarith
  · rw [S03A10A.area_restr hγ ball_del HL hbW hb]
    exact measure_mono half_band

end CriticalFK.P847
