import CriticalFK.P123Rest
import CriticalFK.P123Osc
import MoT.S03A9AE
import MoT.S11ZGB

/-!
# P123: the lateral field near the point 3 as a reflected zero boundary field plus a function

The function is the even part of a harmonic function minus the radial path of the pinned field.
Both have exponential moments of all orders.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P123

/-! ## The radial path of the pinned field on the window [0,2] -/

/-- The exponential of `q sup |X|` on `[0,2]`. -/
def pathSup (q : ℝ) (X : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ⨆ s : ℝ, ENNReal.ofReal (Real.exp (q * |X (min (max s 0) 2)|))

theorem le_pathSup (q : ℝ) (X : C(ℝ, ℝ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    ENNReal.ofReal (Real.exp (q * |X t|)) ≤ pathSup q X := by
  have h := le_iSup (fun s : ℝ => ENNReal.ofReal (Real.exp (q * |X (min (max s 0) 2)|))) t
  rwa [max_eq_left ht.1, min_eq_left ht.2] at h

theorem measurable_pathSup (q : ℝ) : Measurable (pathSup q) :=
  (lowerSemicontinuous_iSup fun s =>
    (show Continuous fun X : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (q * |X (min (max s 0) 2)|)) from
      ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous).measurable

theorem pathSup_radPath {q : ℝ} (hq : 0 ≤ q) (b : TwoSided) :
    pathSup q (S03F3.radPath 2 b) ≤ supExp 2 (2 * √2 * q) b.1 := by
  refine iSup_le fun s => ?_
  set t := min (max s 0) 2 with ht
  have ht0 : 0 ≤ t := le_min (le_max_right _ _) zero_le_two
  have ht2 : t.toNNReal ≤ 2 := by
    rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _
  have hn : (-t).toNNReal = 0 := Real.toNNReal_of_nonpos (by linarith)
  have hv : S03F3.radPath 2 b t = √2 * (b.1 t.toNNReal - b.1 0) := by
    show √2 * ((b.1 t.toNNReal - b.1 0) + (b.2.1 0 (-t).toNNReal - b.2.1 0 0)) = _
    rw [hn]; ring
  have h1 := le_supExp (T := 2) (2 * √2 * q) b.1 ht2
  have h2 := le_supExp (T := 2) (2 * √2 * q) b.1 (s := 0) zero_le_two
  have h3 := abs_sub (b.1 t.toNNReal) (b.1 0)
  have h4 : 0 ≤ √2 * q := by positivity
  rw [hv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases le_total |b.1 t.toNNReal| |b.1 0| with h | h
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) h2
    nlinarith
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) h1
    nlinarith

theorem lintegral_pathSup {q : ℝ} (hq : 0 ≤ q) : ∫⁻ X, pathSup q X ∂S03F3.radLaw 2 ≠ ⊤ := by
  rw [S03F3.radLaw, lintegral_map (measurable_pathSup q) (S03F3.measurable_radPath 2)]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun b => pathSup_radPath hq b)
  have hw : IsProbabilityMeasure wiener := inferInstance
  have h1 : ∫⁻ b : TwoSided, supExp 2 (2 * √2 * q) b.1 ∂twoSided =
      ∫⁻ w, supExp 2 (2 * √2 * q) w ∂wiener := by
    unfold twoSided
    exact (measurePreserving_fst (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod
      (Measure.pi fun _ : Fin 3 => wiener))).lintegral_comp (measurable_supExp _ _)
  rw [h1]
  exact lintegral_supExp_ne_top _ _

/-! ## The coupling -/

/-- The disk and the half-disk at the point 3. -/
abbrev B3 : Window := ballW ((3 : ℝ) : ℂ) 1
abbrev H3 : Window := halfBallW 3 1
abbrev I3 : Set ℝ := Ioo (3 - 1) (3 + 1)

theorem log_window {z : ℂ} (hz : z ∈ Metric.ball ((3 : ℝ) : ℂ) 1) : Real.log ‖z‖ ∈ Icc (0 : ℝ) 2 := by
  have h1 : ‖((3 : ℝ) : ℂ)‖ = 3 := by rw [Complex.norm_real]; norm_num
  have h2 := abs_norm_sub_norm_le z ((3 : ℝ) : ℂ)
  rw [mem_ball_iff_norm] at hz
  rw [h1] at h2
  have h3 := abs_le.1 (h2.trans hz.le)
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  refine ⟨Real.log_nonneg (by linarith [h3.1]), ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith [h3.1])]
  linarith [h3.2]

theorem closed_sub : points H3 ∪ onLine I3 ⊆ Metric.ball ((3 : ℝ) : ℂ) 1 := by
  rintro z (hz | ⟨t, ht, rfl⟩)
  · exact hz.1
  · exact S03A9A.real_ball.2 ht

theorem ball_nz : Metric.ball ((3 : ℝ) : ℂ) 1 ⊆ ({0}ᶜ : Set ℂ) := by
  rintro z hz rfl
  rw [mem_ball_iff_norm, zero_sub, norm_neg, Complex.norm_real] at hz
  norm_num at hz

/-- **The coupling.** On one probability space: a zero boundary field `Z` of the disk, a function `u`,
a path `R`, and a field `Y` with the law of the lateral field. -/
theorem coupling {q : ℝ} (hq : 0 < q) :
    ∃ (Z : PlaneField → Fld B3) (u : PlaneField → ℂ → ℝ) (R : PlaneField → C(ℝ, ℝ))
      (Y : PlaneField → HField) (D E : PlaneField → ℝ≥0∞),
      GFF S11ZG.plane0 Z (fun _ => 0) ∧ AEMeasurable Y S11ZG.plane0 ∧
      S11ZG.plane0.map Y = gaussField hWin latH ∧
      (∀ h, ContinuousOn (u h) (Metric.ball ((3 : ℝ) : ℂ) 1)) ∧
      (∀ᵐ h ∂S11ZG.plane0, restrictField H3 (Y h) = S03F1.evenFld H3 (Z h) +
        regular H3 fun z => S03S2.evenFn (u h) z - R h (Real.log ‖z‖)) ∧
      Measurable D ∧ ∫⁻ h, D h ∂S11ZG.plane0 ≠ ⊤ ∧
      (∀ᵐ h ∂S11ZG.plane0, ∀ w ∈ Metric.closedBall ((3 : ℝ) : ℂ) (1 / 2),
        ENNReal.ofReal (Real.exp (q * |u h w|)) ≤ D h) ∧
      Measurable E ∧ ∫⁻ h, E h ∂S11ZG.plane0 ≠ ⊤ ∧
      ∀ h, ∀ t ∈ Icc (0 : ℝ) 2, ENNReal.ofReal (Real.exp (q * |R h t|)) ≤ E h := by
  have hg : S03F1.IsGauss ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ) S11ZG.plane0 id := S11ZG.plane0_gauss
  have hF : S03F1.IsFree ⊤ S03F1.kerC S11ZG.plane0 id := (S03S2.free_pinned .plane S03F1.circ_pin.1).2
  have hP := hg.prob
  obtain ⟨Z, u, hZ, hu, hs⟩ : ∃ (Z : PlaneField → Fld B3) (u : PlaneField → ℂ → ℝ),
      LQGMetric.IsZeroBoundaryGFF B3 Z S11ZG.plane0 ∧
      (∀ ω, ∃ g, ∃ c : ℝ, (InnerProductSpace.HarmonicOnNhd g (Metric.ball ((3 : ℝ) : ℂ) 1) ∨
        g = fun _ => 0) ∧ u ω = fun z => g z + c) ∧
      ∀ᵐ ω ∂S11ZG.plane0, restrictField B3 (id ω) = Z ω + regular B3 (u ω) :=
    S03S2.split_cell .plane hF (.disk ((3 : ℝ) : ℂ) 1) le_top le_top
  have huh : ∀ ω, InnerProductSpace.HarmonicOnNhd (u ω) (Metric.ball ((3 : ℝ) : ℂ) 1) := fun ω => by
    obtain ⟨g, c, hg, he⟩ := hu ω
    rw [he]
    have hc := InnerProductSpace.harmonicOnNhd_const (s := Metric.ball ((3 : ℝ) : ℂ) 1) c
    rcases hg with hg | hg
    · exact InnerProductSpace.HarmonicOnNhd.add hg hc
    · rw [hg]
      simp
  have huc : ∀ ω, ContinuousOn (u ω) (Metric.ball ((3 : ℝ) : ℂ) 1) := fun ω y hy =>
    (huh ω y hy).1.continuousAt.continuousWithinAt
  obtain ⟨D, hDm, hDf, hD⟩ := rest_sup (S03F2.ker_pin S03F1.circ_pin.1) measurable_id hg
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_top hZ huh hs q
  obtain ⟨R, mR, h⟩ := S03F3.radial_half
  obtain ⟨⟨h1, h2⟩, -⟩ := h (S03S2.free_pinned .half S03F1.semi_pin.1).1
  have hrp : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
  have hlp : IsProbabilityMeasure (gaussField hWin latH) :=
    (S03F3.gauss_self S03F3.exists_latH).1
  have hem : Measurable (S03F1.evenFld hWin : PlaneField → HField) :=
    S03F1.measurable_evenFld S03F2.top_star le_top
  have hR : (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)).map R = S03F3.radLaw 2 := by
    have h3 := congrArg (Measure.map Prod.fst) h2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1, Measure.map_fst_prod,
      measure_univ, one_smul] at h3
  have h1' : AEMeasurable (fun k : HField => k - S03F3.radFld hWin (R k))
      (S11ZG.plane0.map (S03F1.evenFld hWin)) := by
    rw [← S11ZG.half_eq]; exact measurable_snd.comp_aemeasurable h1
  have hY : (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)).map
      (fun k : HField => k - S03F3.radFld hWin (R k)) = gaussField hWin latH := by
    have h3 := congrArg (Measure.map Prod.snd) h2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1, Measure.map_snd_prod,
      measure_univ, one_smul] at h3
  refine ⟨Z, u, fun h => R (S03F1.evenFld hWin h),
    fun h => S03F1.evenFld hWin h - S03F3.radFld hWin (R (S03F1.evenFld hWin h)), D,
    fun h => pathSup q (R (S03F1.evenFld hWin h)), S03S2.gff_iff_zb.2 ⟨hP, hZ⟩,
    h1'.comp_measurable hem, ?_, huc, ?_, hDm, hDf, hD,
    (measurable_pathSup q).comp (mR.comp hem), ?_, fun h t ht => le_pathSup q _ ht⟩
  · rw [← hY, S11ZG.half_eq, AEMeasurable.map_map_of_aemeasurable h1' hem.aemeasurable]
    rfl
  · filter_upwards [hs] with h hh
    have hle : H3 ≤ hWin := inf_le_right
    have hBt : B3 ≤ (⊤ : Window) := le_top
    set X := R (S03F1.evenFld hWin h)
    have c1 : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) :=
      (S03S2.log_cont X).mono fun z hz => S03S2.half_nz hz
    have c2 : ContinuousOn (S03S2.evenFn (u h)) (points H3) :=
      (S03S2.evenFn_cont S03S2.ball_star (huc h)).mono (S03S2.half_le 3 1)
    have c1' : ContinuousOn (fun z : ℂ => -(X (Real.log ‖z‖))) (points hWin) := c1.neg
    have c1h : ContinuousOn (fun z : ℂ => -(X (Real.log ‖z‖))) (points H3) := c1'.mono fun z hz => hle hz
    have e1 : restrictField H3 (S03F1.evenFld hWin h) = S03F1.evenFld H3 (restrictField B3 h) := by
      refine S03S2.fext fun φ => ?_
      rw [S03F1.restrict_eval hle, S03F1.evenFld_eval S03F2.top_star le_top,
        S03F1.evenFld_eval S03S2.ball_star (S03S2.half_le 3 1), S03F1.restrict_eval hBt]
      congr 1
      refine DFunLike.ext _ _ fun z => ?_
      rw [S03S2.evenTest_app S03F2.top_star le_top, S03F1.asTest_apply hBt,
        S03S2.evenTest_app S03S2.ball_star (S03S2.half_le 3 1), S03F1.asTest_apply hle,
        S03F1.asTest_apply hle]
    have e2 : S03F1.evenFld hWin h - S03F3.radFld hWin X =
        S03F1.evenFld hWin h + regular hWin fun z => -(X (Real.log ‖z‖)) := by
      rw [S03S2.reg_neg (S03S2.loc_cont c1)]; exact sub_eq_add_neg _ _
    have hh' : restrictField B3 h = Z h + regular B3 (u h) := hh
    rw [e2, S03S2.rest_add hle, S03S2.rest_reg hle (S03S2.loc_cont c1'), e1, hh',
      S03S2.even_add S03S2.ball_star (S03S2.half_le 3 1),
      S03S2.even_reg S03S2.ball_star (S03S2.half_le 3 1) (huc h), add_assoc,
      ← S03S2.reg_add (S03S2.loc_cont c2) (S03S2.loc_cont c1h)]
    simp only [sub_eq_add_neg]
  · have e : ∫⁻ h, pathSup q (R (S03F1.evenFld hWin h)) ∂S11ZG.plane0 =
        ∫⁻ X, pathSup q X ∂S03F3.radLaw 2 := by
      rw [← hR, S11ZG.half_eq, Measure.map_map mR hem,
        lintegral_map (measurable_pathSup q) (mR.comp hem)]
      rfl
    rw [e]
    exact lintegral_pathSup hq.le

end CriticalFK.P123
