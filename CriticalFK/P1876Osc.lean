import CriticalFK.P348Pair
import IGBlueprint.Lib.N76_1LogCov
import LQGMetric.Papers.GM.S2.SpatialIndepMoment
import MoT.S03F4J

/-! P1876: the harmonic part of the field in a small disk oscillates by at most a constant, up to small probability, with ONE
constant for all places and all sizes of the disk: tests of mass zero have a variance which does not see the scale. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1876
open MoT.S03S2 LQGMetric LQGMetric.GM P348

/-- A bump of radius d at y as a test of the disk of radius r. -/
def bump {r d : ℝ} (hd : 0 < d) (y : ℂ) (hy : ‖y‖ + d < r) : Test (Dk r) :=
  ⟨radBump d hd.le y, (radBump d hd.le y).contDiff, (radBump d hd.le y).hasCompactSupport, by
    refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
      (show Metric.closedBall y d ⊆ (Dk r : Set ℂ) from fun x hx => ?_)
    · by_contra h
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
      exact hx (radProf_eq_zero hd.le h.le)
    · rw [Metric.mem_closedBall, dist_eq_norm] at hx
      refine mem_ball_zero_iff.2 ?_
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this; linarith⟩

theorem bump_apply {r d : ℝ} (hd : 0 < d) (y : ℂ) (hy : ‖y‖ + d < r) (x : ℂ) : bump hd y hy x = radProf d (x - y) := rfl

theorem reg_bump {r d : ℝ} (hd : 0 < d) (y : ℂ) (hy : ‖y‖ + d < r) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g (points (Dk r))) : regular (Dk r) g (bump hd y hy) = g y * ∫ x, radProf d x := by
  rw [reg_apply (loc_cont (harm_cont hg))]
  have h2 : ∫ x, g x * bump hd y hy x = ∫ x, g (y + x) * radProf d x := by
    rw [← integral_add_left_eq_self (fun x => g x * bump hd y hy x) y]
    congr 1; funext x
    rw [bump_apply, add_sub_cancel_left]
  rw [h2]
  refine integral_mul_radial_of_harmonic (Dk r).isOpen hg (fun x hx => ?_) (contDiff_radProf d).continuous
    (fun x hx => radProf_eq_zero hd.le hx.le) (radProf_rot d)
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  refine mem_ball_zero_iff.2 ?_
  have := norm_add_le (x - y) y
  rw [sub_add_cancel] at this; linarith

theorem mass_diff {r d : ℝ} (hd : 0 < d) (y : ℂ) (hy : ‖y‖ + d < r) (h0 : ‖(0:ℂ)‖ + d < r) :
    ∫ x, (bump hd y hy - bump hd 0 h0) x = 0 := (radDiff hd.le y 0).2

/-- The disk of radius R in the coordinates of a small disk. -/
theorem image_big {R s : ℝ} (z : ℂ) (hs : 0 < s) :
    aff z s '' points (S01.diskWindow (-z / s) (R / s)) = points (Dk R) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have key : ∀ w : ℂ, ‖aff z s w‖ = s * dist w (-z / s) := fun w => by
    rw [dist_eq_norm, ← abs_of_pos hs, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    congr 1; unfold aff; field_simp; ring
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 : dist w (-z / s) < R / s := hw
    rw [lt_div_iff₀ hs] at h1
    rw [mem_Dk, key]; linarith
  · intro hx
    refine ⟨(x - z) / s, ?_, aff_inv hs x⟩
    have h1 := key ((x - z) / s)
    rw [aff_inv hs] at h1
    rw [mem_Dk, h1] at hx
    change dist _ _ < _
    rw [lt_div_iff₀ hs]; linarith

/-- Tests of mass zero: the variance of the zoomed field is bounded by the logarithmic covariance, whatever the scale. -/
theorem var_zoom {R r s : ℝ} (hR : 0 < R) (hs : 0 < s) {z : ℂ} (hsub : S01.diskWindow z (s * r) ≤ Dk R) (φ : Test (Dk r))
    (hφ : ∫ x, φ x = 0) : MemLp (fun h => MoT.S03F1.comp (Dk r) (aff z s) h φ) 2 (S01.diskLaw 0 R) ∧
      ∫ h, MoT.S03F1.comp (Dk r) (aff z s) h φ ∂S01.diskLaw 0 R = 0 ∧
      ∫ h, (MoT.S03F1.comp (Dk r) (aff z s) h φ) ^ 2 ∂S01.diskLaw 0 R ≤ logCov φ φ := by
  set W : Window := S01.diskWindow (-z / s) (R / s) with hW
  have hP := P53.disk_probability 0 hR
  have himg := image_big (R := R) z hs
  have hc : MoT.Conf (aff z s) W (Dk R) := ⟨(diff_aff z s).differentiableOn, (inj_aff hs).injOn, fun w hw => himg ▸ mem_image_of_mem _ hw⟩
  have hrW : Dk r ≤ W := fun w hw => by
    have h1 : aff z s w ∈ points (Dk R) := hsub ((conf_aff hs r).maps hw)
    rw [← himg] at h1
    obtain ⟨v, hv, e⟩ := h1
    rwa [inj_aff hs e] at hv
  have hz : IsZeroBoundaryGFF (Dk R) id (S01.diskLaw 0 R) := P40.disk_zeroGFF 0 R
  have h1 := (gff_iff_zb.1 (comp_zb hc himg (gff_iff_zb.2 ⟨hP, hz⟩))).2
  have hadm : ZBAdmissible W := zbAdmissible_of_isBounded Metric.isBounded_ball
  let ψ : Test W := asTest W φ
  have hψ : (ψ : ℂ → ℝ) = φ := funext fun x => MoT.S03F1.asTest_apply hrW φ x
  have e : ∀ h : Fld (Dk R), MoT.S03F1.comp (Dk r) (aff z s) h φ = MoT.S03F1.comp W (aff z s) h ψ := fun h => by
    rw [← rest_comp hc hrW h, MoT.S03F1.restrict_eval hrW]
  have hL : MemLp (fun h : Fld (Dk R) => MoT.S03F1.comp W (aff z s) h ψ) 2 (S01.diskLaw 0 R) :=
    (h1.process.gaussian.hasGaussianLaw_eval ψ).memLp_two
  simp only [e]
  refine ⟨hL, h1.process.centered ψ, ?_⟩
  have h2 : cov[fun h => MoT.S03F1.comp W (aff z s) h ψ, fun h => MoT.S03F1.comp W (aff z s) h ψ; S01.diskLaw 0 R] = _ :=
    h1.process.covariance_eq ψ ψ
  rw [covariance_self hL.aestronglyMeasurable.aemeasurable, variance_of_integral_eq_zero hL.aestronglyMeasurable.aemeasurable (h1.process.centered ψ)] at h2
  have h3 := (Lib.N76_1LogCov.variance_le hadm ψ (by rw [hψ]; exact hφ)).2
  rw [hψ] at h2 h3
  exact h2.le.trans h3

/-- The same for the harmonic part. -/
theorem var_harm {R r κ s : ℝ} (hR : 0 < R) (hr : 0 < r) (hs : 0 < s) {z : ℂ} (hsub : S01.diskWindow z (s * r) ≤ Dk R)
    {M : ℝ → ℝ≥0∞} {w : Fld (Dk R) → Fld (Dk R)} {i : Fld (Dk R) → Fld (Dk r)} {Y : Fld (Dk R) → ℝ} (H : Patch R r κ z s M w i Y)
    (φ : Test (Dk r)) (hφ : ∫ x, φ x = 0) :
    ∫⁻ h, ENNReal.ofReal ((MoT.S03F1.comp (Dk r) (aff z s) (w h) φ) ^ 2) ∂S01.diskLaw 0 R ≤ ENNReal.ofReal (logCov φ φ) := by
  have hP := P53.disk_probability 0 hR
  have hP' := P53.disk_probability 0 hr
  obtain ⟨L, L0, L2⟩ := var_zoom hR hs hsub φ hφ
  have mc : Measurable (MoT.S03F1.comp (U := Dk R) (Dk r) (aff z s)) := MoT.S03F1.measurable_comp (conf_to hs hsub)
  set a : Fld (Dk R) → ℝ := fun h => MoT.S03F1.comp (Dk r) (aff z s) (w h) φ with ha
  set b : Fld (Dk R) → ℝ := fun h => i h φ with hb
  have hab : (fun h => MoT.S03F1.comp (Dk r) (aff z s) h φ) = fun h => a h + b h := funext fun h => by
    rw [H.split h, add_app]
  have mφ : Measurable fun T : Fld (Dk r) => T φ := measurable_distOn_apply φ
  have ma : Measurable a := mφ.comp (mc.comp H.mw)
  have mb : Measurable b := mφ.comp H.mi
  have hz : IsZeroBoundaryGFF (Dk r) id (S01.diskLaw 0 r) := P40.disk_zeroGFF 0 r
  have hbL : MemLp b 2 (S01.diskLaw 0 R) := by
    have h1 : MemLp (fun T : Fld (Dk r) => T φ) 2 ((S01.diskLaw 0 R).map i) := by
      rw [H.law_i hR hr]; exact (hz.process.gaussian.hasGaussianLaw_eval φ).memLp_two
    exact (memLp_map_measure_iff h1.1 H.mi.aemeasurable).1 h1
  have hb0 : ∫ h, b h ∂S01.diskLaw 0 R = 0 := by
    have h1 : ∫ T : Fld (Dk r), T φ ∂(S01.diskLaw 0 R).map i = 0 := by rw [H.law_i hR hr]; exact hz.process.centered φ
    rwa [integral_map H.mi.aemeasurable mφ.aestronglyMeasurable] at h1
  rw [hab] at L
  simp only [show ∀ h, MoT.S03F1.comp (Dk r) (aff z s) h φ = a h + b h from fun h => congrFun hab h] at L0 L2
  have haL : MemLp a 2 (S01.diskLaw 0 R) := by
    have := L.sub hbL
    refine this.ae_eq (ae_of_all _ fun h => ?_)
    simp
  have hind : IndepFun a b (S01.diskLaw 0 R) := by
    have h0 : IndepFun w i (S01.diskLaw 0 R) := by
      refine (indepFun_iff_map_prod_eq_prod_map_map H.mw.aemeasurable H.mi.aemeasurable).2 ?_
      rw [H.law_i hR hr]; exact H.law
    exact h0.comp (mφ.comp mc) mφ
  have hm : ∫ h, a h * b h ∂S01.diskLaw 0 R = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral ma.aestronglyMeasurable mb.aestronglyMeasurable, hb0, mul_zero]
  have hi1 := haL.integrable_sq
  have hi2 := hbL.integrable_sq
  have hi3 : Integrable (fun h => a h * b h) (S01.diskLaw 0 R) := haL.integrable_mul hbL
  have hs2 : ∫ h, (a h + b h) ^ 2 ∂S01.diskLaw 0 R = ∫ h, a h ^ 2 ∂S01.diskLaw 0 R + ∫ h, b h ^ 2 ∂S01.diskLaw 0 R := by
    have e : (fun h => (a h + b h) ^ 2) = fun h => (a h ^ 2 + 2 * (a h * b h)) + b h ^ 2 := funext fun h => by ring
    have hi4 : Integrable (fun h => a h ^ 2 + 2 * (a h * b h)) (S01.diskLaw 0 R) := hi1.add (hi3.const_mul 2)
    rw [e, integral_add hi4 hi2, integral_add hi1 (hi3.const_mul 2), integral_const_mul, hm]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun h => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ ∫ h, b h ^ 2 ∂S01.diskLaw 0 R := integral_nonneg fun h => sq_nonneg _
  linarith

/-- **Oscillation of the harmonic part**, one constant for all places and sizes. -/
theorem osc_tail {r κ : ℝ} (hκ : 0 < κ) (hr : κ < r) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R s : ℝ) (z : ℂ), 0 < R → 0 < s → S01.diskWindow z (s * r) ≤ Dk R →
    ∀ (M : ℝ → ℝ≥0∞) (w : Fld (Dk R) → Fld (Dk R)) (i : Fld (Dk R) → Fld (Dk r)) (Y : Fld (Dk R) → ℝ), Patch R r κ z s M w i Y →
      S01.diskLaw 0 R {h | ¬ ∀ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) →
        MoT.S03F1.comp (Dk r) (aff z s) (w h) = regular (Dk r) g → ∀ v : ℂ, ‖v‖ ≤ κ → |g v - g 0| ≤ C} ≤ ENNReal.ofReal δ := by
  have hr0 : 0 < r := hκ.trans hr
  set d := (r - κ) / 4 with hd'
  have hd : 0 < d := by rw [hd']; linarith
  have h0r : ‖(0:ℂ)‖ + d < r := by rw [norm_zero]; linarith
  set m : ℝ := ∫ x, radProf d x with hm
  have hm0 : 0 < m := integral_radProf_pos hd
  set K' : Set ℂ := Metric.closedBall 0 (κ + d) with hK'
  have hKy : ∀ y ∈ K', ‖y‖ + d < r := fun y hy => by have := mem_closedBall_zero_iff.1 hy; linarith
  have hKr : K' ⊆ points (Dk r) := fun y hy => mem_Dk.2 (by have := hKy y hy; linarith)
  have hKv : volume K' ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set V : ℝ := radK d r with hV
  set A : ℝ≥0∞ := (1 + ENNReal.ofReal (V / m ^ 2)) * volume K' with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hKv
  set c : ℝ := expNegInvGlue (d ^ 2) / m with hc
  have hc0 : 0 ≤ c := div_nonneg (expNegInvGlue.nonneg _) hm0.le
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  set L : ℝ≥0∞ := A / ENNReal.ofReal δ with hL
  have hLt : L ≠ ⊤ := ENNReal.div_ne_top hAt hδ'
  refine ⟨c * (L.toReal + 1), by positivity, fun R s z hR hs hsub M w i Y H => ?_⟩
  have hP := P53.disk_probability 0 hR
  have mc : Measurable (MoT.S03F1.comp (U := Dk R) (Dk r) (aff z s)) := MoT.S03F1.measurable_comp (conf_to hs hsub)
  set T : Fld (Dk R) → Fld (Dk r) := fun h => MoT.S03F1.comp (Dk r) (aff z s) (w h) with hT
  have mT : Measurable T := mc.comp H.mw
  -- a harmonic function read by a field
  have rep : ∀ {k : Fld (Dk r)} {g : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) → k = regular (Dk r) g →
      InteractingSLE.GFF.IsHarmRep (Dk r) (InteractingSLE.GFF.restrictDist (Dk r) k) g := fun {k g} hg hk => by
    refine ⟨hg, fun φ => ?_⟩
    rw [← Lib.N25_2.restrictField_eq le_rfl, hk, rest_reg le_rfl (loc_cont (harm_cont hg)), reg_apply (loc_cont (harm_cont hg))]
  obtain ⟨S, G, mS, hS0, mG, -, hG⟩ := InteractingSLE.GFF.exists_measurable_harmonic_version (P := S01.diskLaw 0 R) (U := Dk r) (D := Dk r)
    le_rfl mT (H.harm.mono fun h ⟨g, h1, h2, _⟩ => ⟨g, rep h1 h2⟩)
  have hSae : ∀ᵐ h ∂S01.diskLaw 0 R, h ∈ S := by rw [ae_iff]; exact hS0
  let Φ : Fld (Dk R) × ℂ → ℝ≥0∞ := fun p => 1 + ENNReal.ofReal ((G p - G (p.1, 0)) ^ 2)
  have mΦ : Measurable Φ := by
    have h1 : Measurable fun p : Fld (Dk R) × ℂ => G (p.1, 0) := mG.comp (measurable_fst.prodMk measurable_const)
    exact measurable_const.add ((mG.sub h1).pow_const 2).ennreal_ofReal
  let E : Fld (Dk R) → ℝ≥0∞ := fun h => ∫⁻ y in K', Φ (h, y)
  have mE : Measurable E := mΦ.lintegral_prod_right'
  have hE : ∫⁻ h, E h ∂S01.diskLaw 0 R ≤ A := by
    change ∫⁻ h, (∫⁻ y in K', Φ (h, y)) ∂S01.diskLaw 0 R ≤ A
    rw [lintegral_lintegral_swap (f := fun h y => Φ (h, y)) mΦ.aemeasurable]
    refine (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet (g := fun _ => 1 + ENNReal.ofReal (V / m ^ 2)) fun y hy => ?_).trans
      (by rw [setLIntegral_const])
    have hy' := hKy y hy
    let φ : Test (Dk r) := bump hd y hy' - bump hd 0 h0r
    have h1 := var_harm hR hr0 hs hsub H φ (mass_diff hd y hy' h0r)
    have h2 : logCov φ φ ≤ V := logCov_radDiff_le hd hr0.le (y := y) (z := 0) (by rw [sub_zero]; linarith)
    have h3 : ∀ᵐ h ∂S01.diskLaw 0 R, Φ (h, y) = 1 + ENNReal.ofReal ((m ^ 2)⁻¹) * ENNReal.ofReal ((T h φ) ^ 2) := by
      filter_upwards [hSae, H.harm] with h hh ⟨g, hg, hgT, _⟩
      have e1 : T h φ = (g y - g 0) * m := by
        change T h (bump hd y hy' - bump hd 0 h0r) = _
        rw [map_sub, show T h = regular (Dk r) g from hgT, reg_bump hd y hy' hg, reg_bump hd 0 h0r hg]; ring
      change 1 + ENNReal.ofReal ((G (h, y) - G (h, 0)) ^ 2) = _
      rw [hG h hh g (rep hg hgT) y (hKr hy), hG h hh g (rep hg hgT) 0 (mem_Dk.2 (by rw [norm_zero]; exact hr0)), e1,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; field_simp
    rw [lintegral_congr_ae h3, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add le_rfl ((mul_le_mul' le_rfl (h1.trans (ENNReal.ofReal_le_ofReal h2))).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact (congrArg ENNReal.ofReal (by rw [div_eq_inv_mul])).le
  have hmark : S01.diskLaw 0 R {h | L + 1 ≤ E h} ≤ ENNReal.ofReal δ := by
    have h1 := (mul_meas_ge_le_lintegral (μ := S01.diskLaw 0 R) mE (L + 1)).trans hE
    have h2 : A ≤ (L + 1) * ENNReal.ofReal δ := by
      have : A = L * ENNReal.ofReal δ := (ENNReal.div_mul_cancel hδ' ENNReal.ofReal_ne_top).symm
      rw [add_mul, ← this]; exact le_self_add
    exact (ENNReal.mul_le_mul_iff_right (by simp) (by finiteness)).1 (h1.trans h2)
  refine (measure_mono_ae ?_).trans hmark
  filter_upwards [hSae] with h hh hbad
  by_contra hE'
  refine hbad fun g hg hgT v hv => ?_
  have hE2 : E h < L + 1 := not_le.1 hE'
  have hB : Metric.closedBall v d ⊆ K' := Metric.closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  refine (abs_sub_le_integral_of_harmonic (Dk r).isOpen hg hd (hB.trans hKr) (g 0)).trans (mul_le_mul_of_nonneg_left ?_ hc0)
  have hgc : ContinuousOn (fun y => 1 + (g y - g 0) ^ 2) K' :=
    continuousOn_const.add ((((harm_cont hg).mono hKr).sub continuousOn_const).pow 2)
  have hgi : IntegrableOn (fun y => 1 + (g y - g 0) ^ 2) K' := hgc.integrableOn_compact (isCompact_closedBall _ _)
  have hEg : E h = ENNReal.ofReal (∫ y in K', (1 + (g y - g 0) ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun y hy => ?_
    change 1 + ENNReal.ofReal ((G (h, y) - G (h, 0)) ^ 2) = _
    rw [hG h hh g (rep hg hgT) y (hKr hy), hG h hh g (rep hg hgT) 0 (mem_Dk.2 (by rw [norm_zero]; exact hr0)),
      ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
  have h5 : ∫ y in K', (1 + (g y - g 0) ^ 2) ≤ L.toReal + 1 := by
    have h6 : (∫ y in K', (1 + (g y - g 0) ^ 2)) = (E h).toReal := by
      rw [hEg, ENNReal.toReal_ofReal (integral_nonneg fun y => by positivity)]
    have h7 := ENNReal.toReal_mono (by finiteness) hE2.le
    rw [ENNReal.toReal_add hLt ENNReal.one_ne_top, ENNReal.toReal_one] at h7
    rw [h6]; exact h7
  refine le_trans ?_ h5
  refine (setIntegral_mono_set hgi (ae_of_all _ fun y => by positivity) (LE.le.eventuallySubset hB)).trans' ?_
  refine setIntegral_mono_on ((((harm_cont hg).mono (hB.trans hKr)).sub continuousOn_const).abs.integrableOn_compact
    (isCompact_closedBall _ _)) (hgi.mono_set hB) Metric.isClosed_closedBall.measurableSet fun y _ => ?_
  have h8 := sq_abs (g y - g 0)
  nlinarith [sq_nonneg (|g y - g 0| - 1), abs_nonneg (g y - g 0)]

end CriticalFK.P1876
#print axioms CriticalFK.P1876.osc_tail
