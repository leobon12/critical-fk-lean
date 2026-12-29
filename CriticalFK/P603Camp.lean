import CriticalFK.P603Mark
import CriticalFK.P603Shift
import CriticalFK.P603Ang

/-! P603, Cameron-Martin for the area mark: the bead seen from an area mark is the free field of the disk with three insertions and a free constant. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03A5 MoT.S03A12 CriticalFK.S49 MoT.S24N8A

variable {γ : ℝ} {Φ : PField × ℂ → ℝ≥0∞}

theorem ring_camp (hγ : γ ∈ Ioo 0 2) (a u : ℝ) (hΦ : Measurable Φ) :
    ∫⁻ G, JA γ Φ (G + regular hWin (mu γ a u)) ∂fr =
      ∫⁻ w in points hWin, ex (γ * mu γ a u w + γ ^ 2 * gq w w / 2) *
        ∫⁻ G, mkR γ Φ (G + regular hWin (fun z => mu γ a u z + γ * bulkKer gq z w), w) ∂fr := by
  have hW : Weylian fr volume (qArea γ) (points hWin) id (points hWin) γ (bulkKer gq) gq :=
    weylian_area hγ cont_gq (fun z _ w _ => symm_gq z w) (by rw [ker_gq]; exact gauss_fr) ((S03S2.fields hγ).1 _ _ _ .half semi_pin.1)
  exact hW.camp ((cont_mu γ a u).mono fun _ hz => hnz hz) (measurable_mkR hΦ γ)

/-! ## Measurability -/

theorem loc_log (y : ℂ) (U : Window) : LocallyIntegrableOn (fun z : ℂ => Real.log ‖z - y‖) (points U) := by
  have h := ((loc_kerC y).neg).locallyIntegrableOn (points U)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp [kerC]

theorem loc_ins3 (γ : ℝ) (y : ℂ) (U : Window) : LocallyIntegrableOn (ins3 γ y) (points U) := by
  have h0 := loc_log 0 U
  simp only [sub_zero] at h0
  have h := ((h0.smul (-γ)).sub ((loc_log 1 U).smul γ)).sub ((loc_log y U).smul γ)
  exact h

theorem measurable_ins3 (γ : ℝ) : Measurable fun p : ℂ × ℂ => ins3 γ p.1 p.2 := by
  unfold ins3
  have h1 : Measurable fun p : ℂ × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  have h2 : Measurable fun p : ℂ × ℂ => Real.log ‖p.2 - 1‖ := Real.measurable_log.comp (measurable_snd.sub_const _).norm
  have h3 : Measurable fun p : ℂ × ℂ => Real.log ‖p.2 - p.1‖ := Real.measurable_log.comp (measurable_snd.sub measurable_fst).norm
  exact ((h1.const_mul _).sub (h2.const_mul _)).sub (h3.const_mul _)

theorem measurable_reg3 (γ : ℝ) : Measurable fun y : ℂ => regular pWin (ins3 γ y) :=
  S03S2.meas_reg (measurable_ins3 γ) fun y => loc_ins3 γ y pWin

/-- The mean over the free field and the constant. -/
def Nm (γ : ℝ) (Φ : PField × ℂ → ℝ≥0∞) (y : ℂ) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ex ((γ - (Q γ - γ)) * u) * ∫⁻ h, Φ (shift (h + regular pWin (ins3 γ y)) u, y) ∂freeP

theorem measurable_Nm (hΦ : Measurable Φ) (γ : ℝ) : Measurable (Nm γ Φ) := by
  have m1 : Measurable fun q : (ℂ × ℝ) × PField => Φ (shift (q.2 + regular pWin (ins3 γ q.1.1)) q.1.2, q.1.1) :=
    hΦ.comp ((measurable_shift2.comp ((S03S2.meas_add measurable_snd ((measurable_reg3 γ).comp measurable_fst.fst)).prodMk measurable_fst.snd)).prodMk
      measurable_fst.fst)
  have m2 : Measurable fun q : ℂ × ℝ => ex ((γ - (Q γ - γ)) * q.2) * ∫⁻ h, Φ (shift (h + regular pWin (ins3 γ q.1)) q.2, q.1) ∂freeP :=
    (measurable_ex.comp (measurable_snd.const_mul _)).mul m1.lintegral_prod_right'
  exact m2.lintegral_prod_right'

theorem measurable_mu (γ a : ℝ) : Measurable fun p : ℝ × ℂ => mu γ a p.1 p.2 := by
  have h : Measurable fun p : ℝ × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  unfold mu
  exact (measurable_fst.sub ((measurable_norm.comp h).const_mul _)).sub (h.const_mul _)

theorem measurable_gq : Measurable fun p : ℂ × ℂ => gq p.1 p.2 := by
  have h := Real.continuous_posLog.measurable
  unfold gq gp
  exact (Real.measurable_log.comp (measurable_fst.sub (continuous_star.measurable.comp measurable_snd)).norm).neg.add
    (((h.comp measurable_fst.norm).add (h.comp measurable_snd.norm)).const_mul _)

theorem measurable_slice (hΦ : Measurable Φ) (γ a : ℝ) :
    Measurable fun q : ℝ × ℂ => ex (-(a * q.1)) * (ex (γ * mu γ a q.1 q.2 + γ ^ 2 * gq q.2 q.2 / 2) *
        ∫⁻ G, mkR γ Φ (G + regular hWin (fun z => mu γ a q.1 z + γ * bulkKer gq z (sw q.2)), q.2) ∂fr) := by
  have m0 : Measurable fun q : ℝ × ℂ => γ * mu γ a q.1 q.2 + γ ^ 2 * gq q.2 q.2 / 2 :=
    ((measurable_mu γ a).const_mul _).add (((measurable_gq.comp (measurable_snd.prodMk measurable_snd)).const_mul _).div_const _)
  have m1 : Measurable fun q : ℝ × ℂ => regular hWin (fun z => mu γ a q.1 z + γ * bulkKer gq z (sw q.2)) := by
    refine S03S2.meas_reg (u := fun (q : ℝ × ℂ) z => mu γ a q.1 z + γ * bulkKer gq z (sw q.2)) ?_ fun q => ?_
    · have h1 : Measurable fun p : (ℝ × ℂ) × ℂ => sw p.1.2 := measurable_sw.comp measurable_fst.snd
      have h2 : Measurable fun p : (ℝ × ℂ) × ℂ => bulkKer gq p.2 (sw p.1.2) :=
        (Real.measurable_log.comp (measurable_snd.sub h1).norm).neg.add (measurable_gq.comp (measurable_snd.prodMk h1))
      exact ((measurable_mu γ a).comp (measurable_fst.fst.prodMk measurable_snd)).add (h2.const_mul _)
    · exact (S03S2.loc_cont ((cont_mu γ a q.1).mono fun _ hz => hnz hz)).add ((loc_bulk cont_gq (sw_im q.2)).smul γ)
  have m2 : Measurable fun p : (ℝ × ℂ) × HField =>
      mkR γ Φ (p.2 + regular hWin (fun z => mu γ a p.1.1 z + γ * bulkKer gq z (sw p.1.2)), p.1.2) :=
    (measurable_mkR hΦ γ).comp ((S03S2.meas_add measurable_snd (m1.comp measurable_fst)).prodMk measurable_fst.snd)
  exact (measurable_ex.comp (measurable_fst.const_mul _).neg).mul ((measurable_ex.comp m0).mul m2.lintegral_prod_right')

/-! ## One mark -/

theorem yw_ne {w : ℂ} (hw : 0 < w.im) {z : ℂ} (hz : z ∈ points pWin) : z ≠ yw w := fun h => by
  have h1 : ‖yw w‖ = 1 := by
    unfold yw; rw [norm_div, norm_star, div_self (norm_ne_zero_iff.2 (w_ne hw))]
  have h2 := (mem_p.1 hz).2
  rw [h, h1] at h2; exact lt_irrefl _ h2

theorem cont_ins3 {w : ℂ} (hw : 0 < w.im) (γ : ℝ) : ContinuousOn (ins3 γ (yw w)) (points pWin) := by
  have c : ∀ y : ℂ, (∀ z ∈ points pWin, z ≠ y) → ContinuousOn (fun z : ℂ => Real.log ‖z - y‖) (points pWin) := fun y hy =>
    (continuous_id.sub continuous_const).norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 (hy z hz))
  have c1 := c 1 fun z hz h => by have := (mem_p.1 hz).2; rw [h, norm_one] at this; exact lt_irrefl _ this
  exact ((cont_logp.const_mul (-γ)).sub (c1.const_mul γ)).sub ((c _ fun z hz => yw_ne hw hz).const_mul γ)

/-- The field with the insertion, seen from the mark. -/
theorem Tm_mark {w : ℂ} (hw : 0 < w.im) (h1 : 1 ≤ ‖w‖) (u : ℝ) (G : HField) :
    Tm γ (G + regular hWin (fun z => mu γ (Q γ - γ) u z + γ * bulkKer gq z w), w) =
      shift (comp pWin (rootH w) G + regular pWin fun z => (γ - (Q γ - γ)) * pw w z + ins3 γ (yw w) z) (u + γ * Real.log ‖w‖) := by
  have hc := conf_rootH hw
  have l1 : LocallyIntegrableOn (fun z => mu γ (Q γ - γ) u z + γ * bulkKer gq z w) (points hWin) :=
    (S03S2.loc_cont ((cont_mu γ (Q γ - γ) u).mono fun _ hz => hnz hz)).add ((loc_bulk cont_gq hw).smul γ)
  have cR : ContinuousOn (fun z => (γ - (Q γ - γ)) * pw w z + ins3 γ (yw w) z) (points pWin) :=
    ((continuous_pw hw).continuousOn.const_mul _).add (cont_ins3 hw γ)
  have h0 : Tm γ (G + regular hWin (fun z => mu γ (Q γ - γ) u z + γ * bulkKer gq z w), w) =
      comp pWin (rootH w) G + regular pWin fun z => (γ - (Q γ - γ)) * pw w z + ins3 γ (yw w) z + (u + γ * Real.log ‖w‖) := by
    unfold Tm
    simp only [sw_eq hw]
    refine S03S2.fext fun φ => ?_
    have cR' : ContinuousOn (fun z => (γ - (Q γ - γ)) * pw w z + ins3 γ (yw w) z + (u + γ * Real.log ‖w‖)) (points pWin) := cR.add continuousOn_const
    obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
    unfold chg comp
    rw [hψ.apply hc.diff hc.inj hc.maps (hc.corr_cont γ), S03S2.add_app, S03S2.add_app, hψ.apply hc.diff hc.inj hc.maps continuousOn_const,
      S03S2.reg_apply l1, S03S2.reg_apply (S03S2.loc_cont cR'), hψ.integral hc.diff hc.inj hc.maps, add_assoc, add_assoc]
    congr 1
    have i1 : Integrable fun z => corr γ (rootH w) z * φ z := S03S2.int_test (S03S2.loc_cont (hc.corr_cont γ)) φ
    have i3 := S03S2.int_test (S03S2.loc_cont cR') φ
    have i2 : Integrable fun z => (mu γ (Q γ - γ) u (rootH w z) + γ * bulkKer gq (rootH w z) w) * φ z := by
      refine (i3.sub i1).congr (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ points pWin
      · have := mark_fun hw h1 (γ := γ) u hz (yw_ne hw hz)
        simp only [Pi.sub_apply, corr, ← this]; ring
      · simp only [Pi.sub_apply, S03F1.test_off φ hz, mul_zero, sub_zero]
    simp only [zero_mul, integral_zero, zero_add]
    rw [← integral_add i2 i1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points pWin
    · simp only [← mark_fun hw h1 (γ := γ) u hz (yw_ne hw hz), corr]; ring
    · simp only [S03F1.test_off φ hz, mul_zero, add_zero]
  rw [h0]
  unfold IGBlueprint.shift
  rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont cR) (S03S2.loc_cont continuousOn_const)]

/-- All constants, for one mark of the half ring. -/
theorem one_mark (hγ : γ ≠ 0) (hΦ : Measurable Φ) {w : ℂ} (hw : 0 < w.im) (h1 : 1 ≤ ‖w‖) :
    ∫⁻ u : ℝ, ex (-((Q γ - γ) * u)) * (ex (γ * mu γ (Q γ - γ) u w + γ ^ 2 * gq w w / 2) *
        ∫⁻ G, mkA γ Φ (G + regular hWin (fun z => mu γ (Q γ - γ) u z + γ * bulkKer gq z w), w) ∂fr) =
      ex (-2 * Real.log ‖w‖ - γ ^ 2 / 2 * Real.log ‖1 - yw w‖) * Nm γ Φ (yw w) := by
  set α := γ - (Q γ - γ) with hα
  let R : PField := regular pWin fun z => α * pw w z + ins3 γ (yw w) z
  let f : ℝ → ℝ≥0∞ := fun u => ex (α * u) * ∫⁻ G, Φ (shift (comp pWin (rootH w) G + R) u, yw w) ∂fr
  have cp : ContinuousOn (fun z => α * pw w z) (points pWin) := (continuous_pw hw).continuousOn.const_mul _
  have e1 : ∀ u : ℝ, ex (-((Q γ - γ) * u)) * (ex (γ * mu γ (Q γ - γ) u w + γ ^ 2 * gq w w / 2) *
        ∫⁻ G, mkA γ Φ (G + regular hWin (fun z => mu γ (Q γ - γ) u z + γ * bulkKer gq z w), w) ∂fr) =
      ex (-2 * Real.log ‖w‖ - γ ^ 2 / 2 * Real.log ‖1 - yw w‖) * f (u + γ * Real.log ‖w‖) := fun u => by
    simp only [f, mkA, Tm_mark hw h1]
    rw [← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add]
    congr 2
    have := weight_fun hγ hw h1 u
    linarith
  simp only [e1]
  rw [lintegral_const_mul' _ _ (ex_ne_top _), lintegral_add_right_eq_self f]
  congr 1
  have hΨ : Measurable fun k : PField => Φ (k + R, yw w) := hΦ.comp ((Lib.N25_2.measurable_add_fld _).prodMk measurable_const)
  have h := exchange hw α hΨ
  have e2 : ∀ u (k : PField), shift k u + R = shift (k + R) u := fun u k => (shift_add' k R u).symm
  simp only [e2] at h
  refine h.trans (lintegral_congr fun u => ?_)
  congr 1
  refine lintegral_congr fun k => ?_
  congr 3
  rw [add_assoc]
  congr 1
  have cn : ContinuousOn (fun z => -α * pw w z) (points pWin) := (continuous_pw hw).continuousOn.const_mul _
  have er := S03S2.reg_add (W := pWin) (f := fun z => -α * pw w z) (g := fun z => α * pw w z + ins3 γ (yw w) z) (S03S2.loc_cont cn)
    (S03S2.loc_cont (cp.add (cont_ins3 hw γ)))
  refine er.symm.trans (S03S2.reg_congr fun z _ => ?_)
  show -α * pw w z + (α * pw w z + ins3 γ (yw w) z) = _
  ring

/-- **The bead seen from an area mark.** -/
theorem bead_free (hγ : γ ∈ Ioo 0 2) (ha : 0 < Q γ - γ) (hΦ : Measurable Φ) :
    ∫⁻ h, ∫⁻ w, mkA γ Φ (h, w) ∂qArea γ h ∂beadMeasure γ (Q γ - γ) =
      ENNReal.ofReal ((Q γ - γ)⁻¹ * (1 / 2)) * circ fun y => ex (-(γ ^ 2 / 2 * Real.log ‖1 - y‖)) * Nm γ Φ y := by
  have mf : Measurable fun y : ℂ => ex (-(γ ^ 2 / 2 * Real.log ‖1 - y‖)) * Nm γ Φ y :=
    (measurable_ex.comp ((Real.measurable_log.comp (measurable_id.const_sub _).norm).const_mul _).neg).mul (measurable_Nm hΦ γ)
  rw [bead_mark hγ ha hΦ, ENNReal.ofReal_mul (inv_pos.2 ha).le, mul_assoc]
  congr 1
  rw [← polar_ring mf]
  have mP : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have e1 : ∀ u : ℝ, ex (-((Q γ - γ) * u)) * ∫⁻ G, JA γ Φ (G + regular hWin (mu γ (Q γ - γ) u)) ∂fr =
      ∫⁻ w in points hWin, ex (-((Q γ - γ) * u)) * (ex (γ * mu γ (Q γ - γ) u w + γ ^ 2 * gq w w / 2) *
        ∫⁻ G, mkR γ Φ (G + regular hWin (fun z => mu γ (Q γ - γ) u z + γ * bulkKer gq z (sw w)), w) ∂fr) := fun u => by
    rw [ring_camp hγ _ _ hΦ, ← lintegral_const_mul' _ _ (ex_ne_top _)]
    exact setLIntegral_congr_fun mP fun w hw => by simp only [sw_eq (show 0 < w.im from hw)]
  simp only [e1]
  rw [lintegral_lintegral_swap (measurable_slice hΦ γ (Q γ - γ)).aemeasurable]
  have hsub : hring ⊆ points hWin := fun w hw => hw.1
  have e2 : ∀ w ∈ points hWin, ∫⁻ u : ℝ, ex (-((Q γ - γ) * u)) * (ex (γ * mu γ (Q γ - γ) u w + γ ^ 2 * gq w w / 2) *
        ∫⁻ G, mkR γ Φ (G + regular hWin (fun z => mu γ (Q γ - γ) u z + γ * bulkKer gq z (sw w)), w) ∂fr) =
      hring.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * Real.log ‖w‖)) *
        (ex (-(γ ^ 2 / 2 * Real.log ‖1 - star w / w‖)) * Nm γ Φ (star w / w))) w := fun w hw => by
    have hw0 : 0 < w.im := hw
    simp only [sw_eq hw0]
    by_cases h : w ∈ hring
    · rw [indicator_of_mem h]
      have h2 := one_mark hγ.1.ne' hΦ hw0 h.2.1
      simp only [mkR, indicator_of_mem h]
      rw [h2, sub_eq_add_neg, ex_add, mul_assoc]
      rfl
    · rw [indicator_of_notMem h]
      simp only [mkR, indicator_of_notMem h, lintegral_zero, mul_zero]
  rw [setLIntegral_congr_fun mP e2, setLIntegral_indicator meas_hring, inter_eq_left.2 hsub]
  rfl

end CriticalFK.P603
