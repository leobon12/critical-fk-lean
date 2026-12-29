import CriticalFK.P619AreaLow
import CriticalFK.P51FiniteTotal
import CriticalFK.P54CylinderGood
import CriticalFK.P63GoodPaths
import CriticalFK.P63FreeField

/-! P619: the critical area of the cylinder near a point has all negative moments; good samples. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.Anc (ballW)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S01 MoT.S03S2

theorem ball_deleted {z : ℂ} {r : ℝ} (hz : r ≤ ‖z‖) {w : ℂ} (hw : w ∈ Metric.ball z r) : w ≠ 0 := by
  rintro rfl
  rw [Metric.mem_ball, dist_zero_left] at hw; linarith

/-- For almost every path: the lateral mass of a small disk is comparable to the mass of the whole-plane field. -/
theorem lat_neg {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) (hd : Disjoint (Metric.ball z r) (Metric.sphere 0 1)) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, lateralCritical ω (Metric.ball z (r / 2)) ^ (-q) ∂shapeLaw < ⊤ := by
  have mF : Measurable fun h : PlaneField => Fq z r h ^ (-q) := (measurable_Fq z r).pow_const _
  have h1 := whole_neg hr hd hq
  have h2 := P63.law_frl mF
  have mfrl : AEMeasurable (fun p : C(ℝ, ℝ) × PlaneField => Fq z r (P63.frl p) ^ (-q)) (MoT.Pf.S24_N7.muW.prod P63.Lt) := by
    have h := MoT.S04L4.pinned_law .cylinder (Or.inl ⟨rfl, rfl, rfl⟩)
    rw [P63.radLaw_one] at h
    exact mF.comp_aemeasurable h.1
  rw [h2, lintegral_prod _ mfrl] at h1
  have hae : ∀ᵐ w ∂MoT.Pf.S24_N7.muW, ∫⁻ Y, Fq z r (P63.frl (w, Y)) ^ (-q) ∂P63.Lt < ⊤ := ae_lt_top' mfrl.lintegral_prod_right' h1.ne
  have hmu : NeZero MoT.Pf.S24_N7.muW := ⟨by
    intro h0
    have hP := P52.wholePlane_probability
    have h3 := P63.law_frl (Φ := fun _ => 1) measurable_const
    rw [h0, Measure.zero_prod, lintegral_zero_measure, lintegral_const, one_mul] at h3
    exact zero_ne_one (h3.symm.trans hP.measure_univ)⟩
  obtain ⟨w, hw, hwg⟩ := (hae.and P63.ae_good_muW).exists
  set V := ballW z r
  have hVd : V ≤ deletedPlane := fun u hu => MoT.S08K.mem_del.2 (ball_deleted hz hu)
  have hbV : Metric.ball z (r / 2) ⊆ points V := Metric.ball_subset_ball (by linarith)
  have hlog : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (points V) := P47.continuousOn_lognorm.mono hVd
  have hg : ContinuousOn (fun u : ℂ => -w (Real.log ‖u‖) + -(2 * Real.log ‖u‖)) (points V) :=
    ((w.continuous.comp_continuousOn hlog).neg).add (hlog.const_mul 2).neg
  have hK : Metric.closedBall z (r / 2) ⊆ points V := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨A, hA⟩ := (isCompact_closedBall z (r / 2)).exists_bound_of_continuousOn (hg.mono hK)
  have key : ∀ᵐ ω ∂shapeLaw, ENNReal.ofReal (Real.exp (-(2 * A))) * Fq z r (P63.frl (w, ω.2.2)) ≤ lateralCritical ω (Metric.ball z (r / 2)) := by
    filter_upwards [good] with ω hω
    have hne : criticalChaos (Lat ω) ≠ 0 := by
      intro h0
      have h3 := hω.1.2.2 (points V) V.isOpen hVd ⟨z, Metric.mem_ball_self hr⟩
      rw [lateralCritical, h0] at h3; simp at h3
    have h4 : lateralCritical ω (Metric.ball z (r / 2)) = criticalChaos (restrictField V (Lat ω)) (Metric.ball z (r / 2)) := by
      rw [P54.criticalChaos_restrict_nonzero hVd hne, Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.2 hbV]; rfl
    have h5 : restrictField V (Lat ω) = restrictField V (P63.frl (w, ω.2.2)) + regular V fun u => -w (Real.log ‖u‖) + -(2 * Real.log ‖u‖) := by
      have hl2 : LocallyIntegrableOn (fun u : ℂ => 2 * Real.log ‖u‖) (points deletedPlane) := loc_cont (P47.continuousOn_lognorm.const_mul 2)
      have hw2 : LocallyIntegrableOn (fun u : ℂ => w (Real.log ‖u‖)) (points V) := loc_cont (w.continuous.comp_continuousOn hlog)
      have e1 : restrictField V (Lat ω) = restrictField V ω.2.2 + -regular V (fun u => 2 * Real.log ‖u‖) := by
        have : Lat ω = lateralField ω + regular deletedPlane (fun u => -(2 * Real.log ‖u‖)) := by
          rw [reg_neg hl2]; exact sub_eq_add_neg _ _
        rw [this, rest_add hVd, rest_reg (g := fun u => -(2 * Real.log ‖u‖)) hVd hl2.neg, reg_neg (loc_cont (hlog.const_mul 2)), lateralField, rest_rest hVd le_top]
      have e2 : restrictField V (P63.frl (w, ω.2.2)) = restrictField V ω.2.2 + regular V (fun u => w (Real.log ‖u‖)) := by
        rw [P63.frl, rest_add le_top, rest_reg le_top ((P63.locInt_path hwg).locallyIntegrableOn _)]
      have e3 : regular V (fun u => -w (Real.log ‖u‖) + -(2 * Real.log ‖u‖)) =
          -regular V (fun u => w (Real.log ‖u‖)) + -regular V (fun u => 2 * Real.log ‖u‖) := by
        rw [← reg_neg hw2, ← reg_neg (loc_cont (hlog.const_mul 2))]
        exact reg_add (f := fun u => -w (Real.log ‖u‖)) (g := fun u => -(2 * Real.log ‖u‖)) hw2.neg (loc_cont (hlog.const_mul 2)).neg
      rw [e1, e2, e3]
      abel
    rw [h4, h5, Fq]
    exact weyl_ge _ hg Metric.isOpen_ball.measurableSet hbV fun u hu => (abs_le.1 (hA u (Metric.ball_subset_closedBall hu))).1
  have mL : Measurable fun ω : ShapeSample => ω.2.2 := measurable_snd.snd
  have hmp : MeasurePreserving (fun ω : ShapeSample => ω.2.2) shapeLaw P63.Lt :=
    (measurePreserving_snd (μ := vectorWiener) (ν := lateralLaw)).comp (measurePreserving_snd (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw))
  have mY : Measurable fun Y : PlaneField => Fq z r (P63.frl (w, Y)) ^ (-q) :=
    mF.comp (show Measurable fun Y : PlaneField => Y + regular ⊤ fun z => w (Real.log ‖z‖) from MoT.S03S2.meas_add measurable_id measurable_const)
  have h6 : ∫⁻ ω, Fq z r (P63.frl (w, ω.2.2)) ^ (-q) ∂shapeLaw < ⊤ := (hmp.lintegral_comp mY).trans_lt hw
  have h7 : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * A * q)) * Fq z r (P63.frl (w, ω.2.2)) ^ (-q) ∂shapeLaw < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h6
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h7
  · filter_upwards [key] with ω hω
    have e0 : ENNReal.ofReal (Real.exp (-(2 * A))) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    calc _ ≤ (ENNReal.ofReal (Real.exp (-(2 * A))) * Fq z r (P63.frl (w, ω.2.2))) ^ (-q) := by
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]; exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hω hq.le)
      _ = _ := by
          have e1 : ENNReal.ofReal (Real.exp (-(2 * A))) ^ q = ENNReal.ofReal (Real.exp (-(2 * A * q))) := by
            rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
          have e2 : ENNReal.ofReal (Real.exp (-(2 * A * q))) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ hq.le, e1,
            ENNReal.mul_inv (Or.inl e2) (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]

/-- On a bounded set the lateral mass is at most the cylinder mass times a power of the oscillation. -/
theorem lateral_le_cyl' {a : ℝ} (ha : 0 < a) {ω : ShapeSample} (hω : (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0) {n : ℕ} {S : Set ℂ} (hS : MeasurableSet S)
    (hSn : ∀ z ∈ S, |Real.log ‖z‖| ≤ n) : lateralCritical ω S ≤ osc a 0 n ω ^ (2 / a) * criticalCylinderMeasure ω S := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖))) :=
    (((P47.measurable_radial_plane 0).comp (measurable_const.prodMk measurable_id)).const_mul (-2)).exp.ennreal_ofReal
  rw [criticalCylinderMeasure, withDensity_apply _ hS, ← lintegral_const_mul _ hm, ← setLIntegral_one]
  refine setLIntegral_mono' hS fun z hz => ?_
  have h1 := ENNReal.rpow_le_rpow (radial_osc (a := a) ha.le hω (hSn z hz)) (show 0 ≤ 2 / a by positivity)
  have h2 : ENNReal.ofReal (Real.exp (a * radialDeficit 0 ω (Real.log ‖z‖))) ^ (2 / a) = ENNReal.ofReal (Real.exp (2 * radialDeficit 0 ω (Real.log ‖z‖))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; field_simp
  rw [h2] at h1
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (2 * radialDeficit 0 ω (Real.log ‖z‖))) *
        ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

theorem measurable_cylS {S : Set ℂ} (hS : MeasurableSet S) : Measurable fun ω => criticalCylinderMeasure ω S :=
  (Measure.measurable_coe hS).comp (P47.measurable_criticalCylinderMeasure P47.measurable_lateralCritical)

/-- **All negative moments of the cylinder area near a point.** -/
theorem cyl_neg {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) (hd : Disjoint (Metric.ball z r) (Metric.sphere 0 1)) {n : ℕ}
    (hn : ∀ w ∈ Metric.ball z (r / 2), |Real.log ‖w‖| ≤ n) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, criticalCylinderMeasure ω (Metric.ball z (r / 2)) ^ (-q) ∂shapeLaw < ⊤ := by
  have h1 := lat_neg hr hz hd (q := 2 * q) (by positivity)
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun ω => osc (4 * q) 0 n ω + lateralCritical ω (Metric.ball z (r / 2)) ^ (-(2 * q))) ?_) ?_
  · filter_upwards [P44.radial_starts_ae, good] with ω hω hg
    have h2 := lateral_le_cyl' (a := 4 * q) (by positivity) hω Metric.isOpen_ball.measurableSet hn
    set X := osc (4 * q) 0 n ω
    set L := lateralCritical ω (Metric.ball z (r / 2))
    set C := criticalCylinderMeasure ω (Metric.ball z (r / 2))
    have hX1 : 1 ≤ X := osc_ge_one (by positivity) _ _ _
    rcases eq_or_ne X ⊤ with hX | hX
    · simp [hX]
    have hX0 : X ^ (2 / (4 * q)) ≠ 0 := (ENNReal.rpow_pos (zero_lt_one.trans_le hX1) hX).ne'
    have hXt : X ^ (2 / (4 * q)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hX
    have h3 : C⁻¹ ≤ X ^ (2 / (4 * q)) * L⁻¹ := by
      rw [ENNReal.inv_le_iff_inv_le, ENNReal.mul_inv (Or.inl hX0) (Or.inl hXt), inv_inv]
      calc _ ≤ (X ^ (2 / (4 * q)))⁻¹ * (X ^ (2 / (4 * q)) * C) := by gcongr
        _ = C := by rw [← mul_assoc, ENNReal.inv_mul_cancel hX0 hXt, one_mul]
    calc C ^ (-q) = C⁻¹ ^ q := by rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
      _ ≤ (X ^ (2 / (4 * q)) * L⁻¹) ^ q := ENNReal.rpow_le_rpow h3 hq.le
      _ ≤ _ := mul_rpow_split _ _ hq.le
      _ = _ := by
          rw [← ENNReal.rpow_mul, show 2 / (4 * q) * (2 * q) = 1 by field_simp; norm_num, ENNReal.rpow_one, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  · rw [lintegral_add_left (measurable_osc _ _ _)]
    exact ENNReal.add_lt_top.2 ⟨(lintegral_osc_le _ _ _).trans_lt ENNReal.ofReal_lt_top, h1⟩

/-- The two disks: one inside, one outside of the unit circle. -/
def bIn : Set ℂ := Metric.ball (2 / 3 : ℂ) (1 / 3 / 2)
def bOut : Set ℂ := Metric.ball (4 / 3 : ℂ) (1 / 3 / 2)

theorem norm_near {c : ℝ} (hc : 0 ≤ c) {r : ℝ} {w : ℂ} (hw : w ∈ Metric.ball (c : ℂ) r) : c - r < ‖w‖ ∧ ‖w‖ < c + r := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have h1 : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc]
  have h2 := abs_norm_sub_norm_le w (c : ℂ)
  rw [h1] at h2
  constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]

theorem log_bound {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 3 / 2) : |Real.log x| ≤ (1 : ℕ) := by
  have hx : 0 < x := by linarith
  have h2 := Real.log_le_sub_one_of_pos hx
  have h3 := Real.one_sub_inv_le_log_of_pos hx
  have h4 : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx (by norm_num)]; linarith
  rw [abs_le]; push_cast; constructor <;> linarith

theorem bIn_norm {w : ℂ} (hw : w ∈ bIn) : 1 / 2 < ‖w‖ ∧ ‖w‖ < 1 := by
  have h := norm_near (c := 2 / 3) (by norm_num) (r := 1 / 3 / 2) (by push_cast; exact hw)
  constructor <;> linarith [h.1, h.2]

theorem bOut_norm {w : ℂ} (hw : w ∈ bOut) : 1 < ‖w‖ ∧ ‖w‖ ≤ 3 / 2 := by
  have h := norm_near (c := 4 / 3) (by norm_num) (r := 1 / 3 / 2) (by push_cast; exact hw)
  constructor <;> linarith [h.1, h.2]

theorem neg_in {q : ℝ} (hq : 0 < q) : ∫⁻ ω, criticalCylinderMeasure ω bIn ^ (-q) ∂shapeLaw < ⊤ := by
  refine cyl_neg (z := 2 / 3) (r := 1 / 3) (by norm_num) (by norm_num) ?_ (n := 1) (fun w hw => log_bound (bIn_norm hw).1.le (by linarith [(bIn_norm hw).2])) hq
  refine Set.disjoint_left.2 fun w hw hs => ?_
  have h := norm_near (c := 2 / 3) (by norm_num) (r := 1 / 3) (by push_cast; exact hw)
  rw [mem_sphere_zero_iff_norm] at hs; linarith [h.2]

theorem neg_out {q : ℝ} (hq : 0 < q) : ∫⁻ ω, criticalCylinderMeasure ω bOut ^ (-q) ∂shapeLaw < ⊤ := by
  refine cyl_neg (z := 4 / 3) (r := 1 / 3) (by norm_num) (by norm_num) ?_ (n := 1) (fun w hw => log_bound (by linarith [(bOut_norm hw).1]) (bOut_norm hw).2) hq
  refine Set.disjoint_left.2 fun w hw hs => ?_
  have h := norm_near (c := 4 / 3) (by norm_num) (r := 1 / 3) (by push_cast; exact hw)
  rw [mem_sphere_zero_iff_norm] at hs; linarith [h.1]

theorem total_neg {q : ℝ} (hq : 0 < q) : ∫⁻ ω, criticalTotal ω ^ (-q) ∂shapeLaw < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun ω => by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) hq.le)) (neg_in hq)

end CriticalFK.P619
