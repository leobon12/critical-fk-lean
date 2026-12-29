import CriticalFK.P08LateralCoupling
import MoT.S03A10AF

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal

namespace CriticalFK.P08

theorem band_log {x : ℝ} {z : ℂ} (hz : z ∈ Anc.band x) :
    Real.log ‖z‖ ∈ Icc x (x + 1) := by
  have hn : 0 < ‖z‖ := (Real.exp_pos x).trans_le hz.1
  exact ⟨(Real.le_log_iff_exp_le hn).2 hz.1, (Real.log_le_iff_le_exp hn).2 hz.2⟩

theorem band_deleted (x : ℝ) : Anc.band x ⊆ points deletedPlane := by
  intro z hz
  rw [S03A6B.points_del]
  have hn : 0 < ‖z‖ := (Real.exp_pos x).trans_le hz.1
  exact norm_ne_zero_iff.1 hn.ne'

theorem negative_band_half : Anc.band (-3) ⊆ Metric.ball (0 : ℂ) (1 / 2 : ℝ) := by
  intro z hz
  rw [mem_ball_zero_iff]
  apply lt_of_le_of_lt hz.2
  norm_num only [neg_add_cancel_left]
  have he : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)).2 (by norm_num; exact he)

theorem gamma_charge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    0 ≤ γ * MoT.Q γ ∧ γ * MoT.Q γ ≤ 4 := by
  have he : γ * MoT.Q γ = 2 + γ ^ 2 / 2 := by
    unfold MoT.Q QuantumZipper.Qc
    field_simp [hγ.1.ne']
  rw [he]
  constructor <;> nlinarith [hγ.1, hγ.2, sq_nonneg γ]

theorem restrict_sub {V U : Window} (hVU : V ≤ U) (a b : Fld U) :
    restrictField V (a - b) = restrictField V a - restrictField V b := by
  refine S03S2.fext fun φ => ?_
  have sub_app (c d : Fld V) : (c - d) φ = c φ - d φ := rfl
  rw [sub_app, S03F1.restrict_eval hVU, S03F1.restrict_eval hVU,
    S03F1.restrict_eval hVU]
  rfl

theorem restrict_lateral (γ : ℝ) (h : PlaneField) :
    restrictField deletedPlane (latField γ h) =
      latField γ (restrictField deletedPlane h) := by
  have hl : LocallyIntegrableOn (S03A6B.lg γ) (points (⊤ : Window)) := by
    have h1 := (QuantumZipper.K3.locallyIntegrable_log_norm.smul (-MoT.Q γ))
    have h2 : LocallyIntegrable (S03A6B.lg γ) := by
      refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, S03A6B.lg]
      ring
    exact h2.locallyIntegrableOn _
  rw [S03A6B.latField_eq, S03A6B.latField_eq, S03S2.rest_add le_top,
    S03S2.rest_reg le_top hl]

/-- The continuous correction on the negative strip has a uniform
deterministic charge factor. The two random factors bound the harmonic
and radial parts separately. -/
theorem negative_strip_comparison {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {H R Z : PlaneField} (he : H = R + Z) {g : ℂ → ℝ}
    (hg : InteractingSLE.GFF.IsHarmRep (ballW 0 1)
      (InteractingSLE.GFF.restrictDist (ballW 0 1) R) g)
    (X : C(ℝ, ℝ)) (hX : LocallyIntegrable (fun z : ℂ => X (Real.log ‖z‖)))
    (hZ : AreaGood γ (restrictField (ballW 0 1) Z))
    (hL : AreaGood γ (restrictField deletedPlane (H - S03F3.radFld ⊤ X)))
    {D B : ℝ≥0∞}
    (hD : ∀ z ∈ Metric.closedBall 0 (1 / 2 : ℝ),
      ENNReal.ofReal (Real.exp (2 * |g z|)) ≤ D)
    (hB : ∀ t ∈ Icc (-3 : ℝ) (-2), ENNReal.ofReal (Real.exp (2 * |X t|)) ≤ B) :
    F12.normalizedStripMass γ (-3) (H - S03F3.radFld ⊤ X) ≤
      (ENNReal.ofReal (Real.exp 12) * D * B) *
        F12.normalizedDiskMass γ (restrictField (ballW 0 1) Z) := by
  let W : Window := ballW 0 1 ⊓ deletedPlane
  have hWU : W ≤ ballW 0 1 := inf_le_left
  have hWV : W ≤ deletedPlane := inf_le_right
  have hS : Anc.band (-3) ⊆ points W := fun z hz =>
    ⟨(Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) (negative_band_half hz),
      band_deleted _ hz⟩
  have hm := S03A6B.measurableSet_band (-3)
  have hgc : ContinuousOn g (points (ballW 0 1)) :=
    fun z hz => (hg.1 z hz).1.continuousAt.continuousWithinAt
  have hxc : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points W) :=
    X.continuous.comp_continuousOn (ContinuousOn.log continuous_norm.continuousOn
      fun z hz => norm_ne_zero_iff.2 (by
        have hz' : z ∈ points deletedPlane := hz.2
        rw [S03A6B.points_del] at hz'
        exact hz'))
  have hlc := (S03A6B.lg_cont (γ := γ) S03A6B.del_ne0).mono hWV
  let u : ℂ → ℝ := fun z => g z - X (Real.log ‖z‖) + S03A6B.lg γ z
  have huc : ContinuousOn u (points W) := ((hgc.mono hWU).sub hxc).add hlc
  have hR : restrictField (ballW 0 1) R = regular (ballW 0 1) g := by
    rw [Lib.N25_2.restrictField_eq le_top]
    exact S03F2.eq_regular hg.2
  have hRW : restrictField W R = regular W g := by
    rw [← S03S2.rest_rest hWU le_top R, hR, S03S2.rest_reg hWU (S03S2.loc_cont hgc)]
  have hLW : restrictField W
      (latField γ (restrictField deletedPlane (H - S03F3.radFld ⊤ X))) =
      restrictField W (restrictField (ballW 0 1) Z) + regular W u := by
    rw [S03A6B.latField_eq, S03S2.rest_add hWV,
      S03S2.rest_reg hWV (S03S2.loc_cont (S03A6B.lg_cont S03A6B.del_ne0)),
      S03S2.rest_rest hWV le_top, restrict_sub le_top, he, S03S2.rest_add le_top,
      hRW, S03F3.radFld, S03S2.rest_reg le_top (hX.locallyIntegrableOn _),
      S03S2.rest_rest hWU le_top]
    rw [show regular W u = (regular W g - regular W (fun z => X (Real.log ‖z‖))) +
      regular W (S03A6B.lg γ) from by
        change regular W (fun z => (g z + -X (Real.log ‖z‖)) + S03A6B.lg γ z) = _
        rw [
          S03S2.reg_add (f := fun z => g z + -X (Real.log ‖z‖))
            (g := S03A6B.lg γ) (S03S2.loc_cont ((hgc.mono hWU).add hxc.neg)) (S03S2.loc_cont hlc),
          S03S2.reg_add (f := g) (g := fun z => -X (Real.log ‖z‖))
            (S03S2.loc_cont (hgc.mono hWU)) (S03S2.loc_cont hxc.neg),
          S03S2.reg_neg (S03S2.loc_cont hxc), sub_eq_add_neg]]
    abel
  have hZW := (S03A4.area_chart hγ hZ (S03S2.conf_incl hWU)).1
  rw [S03S2.chg_incl γ hWU] at hZW
  obtain ⟨hLL, hLLarea⟩ := S03A2M.area_add hγ hL
    (S03A6B.lg_cont (γ := γ) S03A6B.del_ne0)
  rw [← S03A6B.latField_eq] at hLL
  have harea : planeArea γ (latField γ (H - S03F3.radFld ⊤ X)) (Anc.band (-3)) ≤
      (ENNReal.ofReal (Real.exp 12) * D * B) *
        qArea γ (restrictField (ballW 0 1) Z) (Metric.ball 0 (1 / 2 : ℝ)) := by
    unfold planeArea
    rw [restrict_lateral, ← S03A10A.area_restr hγ hWV hLL hS hm, hLW,
      (S03A2M.area_add hγ hZW huc).2]
    refine le_trans (S03A6B.dens_le (c := ENNReal.ofReal (Real.exp 12) * D * B) hm ?_) ?_
    · intro z hz
      have hlog := band_log hz
      have hq := gamma_charge hγ
      have hexp : γ * u z ≤ 12 + 2 * |g z| + 2 * |X (Real.log ‖z‖)| := by
        have hg' : γ * g z ≤ 2 * |g z| :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) hγ.1.le).trans
            (mul_le_mul_of_nonneg_right hγ.2.le (abs_nonneg _))
        have hx' : γ * -X (Real.log ‖z‖) ≤ 2 * |X (Real.log ‖z‖)| :=
          (mul_le_mul_of_nonneg_left (neg_le_abs _) hγ.1.le).trans
            (mul_le_mul_of_nonneg_right hγ.2.le (abs_nonneg _))
        have hq' := mul_le_mul_of_nonneg_left (show -Real.log ‖z‖ ≤ 3 by linarith [hlog.1]) hq.1
        dsimp [u, S03A6B.lg]
        nlinarith
      calc ENNReal.ofReal (Real.exp (γ * u z)) ≤
          ENNReal.ofReal (Real.exp (12 + 2 * |g z| + 2 * |X (Real.log ‖z‖)|)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp)
        _ = ENNReal.ofReal (Real.exp 12) * ENNReal.ofReal (Real.exp (2 * |g z|)) *
            ENNReal.ofReal (Real.exp (2 * |X (Real.log ‖z‖)|)) := by
              rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl
          (hD z (Metric.ball_subset_closedBall (negative_band_half hz))))
          (hB _ ⟨hlog.1, by linarith [hlog.2]⟩)
    · apply mul_le_mul' le_rfl
      rw [S03A10A.area_restr hγ hWU hZ hS hm]
      exact measure_mono negative_band_half
  unfold F12.normalizedStripMass F12.normalizedDiskMass
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right harea _

end CriticalFK.P08
