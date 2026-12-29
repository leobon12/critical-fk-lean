import CriticalFK.P127Free
import CriticalFK.S04DefsLimits
import MoT.S06P9A
import QLE.GbReg

/-! P127: the disk field of Section 4 in the disk chart is the lateral field read in the chart plus an explicit
function; the lower bound of that function. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 CriticalFK.S04 MoT.Anc MoT.S03F1 MoT.S03S2

instance : IsProbabilityMeasure stripNoiseLaw := by unfold stripNoiseLaw; infer_instance

/-- The chart of the disk in the strip, and its abscissa. -/
def lch (z : ℂ) : ℂ := Complex.log (uncayley z)
def tau (z : ℂ) : ℝ := Real.log ‖uncayley z‖

theorem conf_lch : Conf lch dWin quantumStrip :=
  ⟨MoT.S06P9.conf_log.diff.comp conf_unc.diff conf_unc.maps, MoT.S06P9.conf_log.inj.comp conf_unc.inj conf_unc.maps,
    MoT.S06P9.conf_log.maps.comp conf_unc.maps⟩

theorem unc_ne {z : ℂ} (hz : z ∈ points dWin) : uncayley z ≠ 0 := half_nz (conf_unc.maps hz)

theorem lch_re (z : ℂ) : (lch z).re = tau z := Complex.log_re _

theorem cont_tau : ContinuousOn tau (points dWin) :=
  ContinuousOn.log (conf_unc.diff.continuousOn.norm) fun _ hz => norm_ne_zero_iff.2 (unc_ne hz)

theorem measurable_unc : Measurable uncayley := by unfold uncayley; fun_prop
theorem measurable_tau : Measurable tau := Real.measurable_log.comp measurable_unc.norm

theorem pm_ne {z : ℂ} (hz : z ∈ points dWin) : 1 - z ≠ 0 ∧ 1 + z ≠ 0 := by
  rw [mem_disk] at hz
  constructor <;> intro h
  · rw [← sub_eq_zero.1 h, norm_one] at hz; exact lt_irrefl _ hz
  · rw [show z = -1 by linear_combination h, norm_neg, norm_one] at hz; exact lt_irrefl _ hz

theorem deriv_lch {z : ℂ} (hz : z ∈ points dWin) : deriv lch z = 2 / ((1 - z) * (1 + z)) := by
  obtain ⟨h1, h2⟩ := pm_ne hz
  have d : HasDerivAt uncayley ((Complex.I * (0 + 1) * (1 - z) - Complex.I * (1 + z) * (0 - 1)) / (1 - z) ^ 2) z := by
    unfold uncayley
    exact (((hasDerivAt_const z 1).add (hasDerivAt_id z)).const_mul Complex.I).div
      ((hasDerivAt_const z 1).sub (hasDerivAt_id z)) h1
  have hs : uncayley z ∈ Complex.slitPlane := Or.inr (show 0 < (uncayley z).im from conf_unc.maps hz).ne'
  have := (d.clog hs).deriv
  rw [show lch = fun z => Complex.log (uncayley z) from rfl, this]
  unfold uncayley
  have hI := Complex.I_ne_zero
  field_simp
  ring

/-- `log |f'| ≥ |log |u|| - log 2`. -/
theorem corr_ge {γ : ℝ} (hQ : 0 ≤ Q γ) {z : ℂ} (hz : z ∈ points dWin) : Q γ * (|tau z| - Real.log 2) ≤ corr γ lch z := by
  obtain ⟨h1, h2⟩ := pm_ne hz
  have n1 := norm_pos_iff.2 h1
  have n2 := norm_pos_iff.2 h2
  refine mul_le_mul_of_nonneg_left ?_ hQ
  have hz1 : ‖z‖ < 1 := mem_disk.1 hz
  have b1 : ‖1 - z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have b2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have l1 := Real.log_le_log n1 b1
  have l2 := Real.log_le_log n2 b2
  have e1 : tau z = Real.log ‖1 + z‖ - Real.log ‖1 - z‖ := by
    unfold tau uncayley
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Real.log_div n2.ne' n1.ne']
  rw [deriv_lch hz, norm_div, norm_mul, Complex.norm_ofNat, Real.log_div two_ne_zero (mul_pos n1 n2).ne', Real.log_mul n1.ne' n2.ne', e1]
  rcases abs_cases (Real.log ‖1 + z‖ - Real.log ‖1 - z‖) with h | h <;> rw [h.1] <;> linarith

/-- The constant of the disk field. -/
def cst (γ s : ℝ) (ω : StripNoise) : ℝ := perimeterShift γ (s / boundaryScale γ) (shapePerimeter γ ω)

/-- The explicit function, without the constant. -/
def ufn (γ : ℝ) (b : TwoSided) (z : ℂ) : ℝ := corr γ lch z + hat 2 (drift γ) b (tau z)

/-- The disk field in the disk chart, as an explicit expression. -/
def Gf (γ s : ℝ) (ω : StripNoise) : Fld dWin :=
  shift (S03F1.comp dWin uncayley ω.2 + regular dWin (ufn γ ω.1)) (cst γ s ω)

theorem comp_exp (k : HField) : S03F1.comp dWin lch (S03F1.comp quantumStrip Complex.exp k) = S03F1.comp dWin uncayley k := by
  unfold S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp MoT.S06P9.conf_exp.diff MoT.S06P9.conf_exp.inj MoT.S06P9.conf_exp.maps continuousOn_const
    conf_lch.diff conf_lch.inj conf_lch.maps continuousOn_const k]
  refine Lib.N21_2Fin.pullAdd_congr_window k (fun z hz => ?_) fun z _ => by simp
  exact Complex.exp_log (unc_ne hz)

theorem cont_ufn (γ : ℝ) {b : TwoSided} (hb : Good b) : ContinuousOn (ufn γ b) (points dWin) :=
  (conf_lch.corr_cont γ).add ((cont_hat hb 2 _).comp_continuousOn cont_tau)

theorem field_eq (γ s : ℝ) {ω : StripNoise} (hb : Good ω.1) : chg γ dWin lch (S04.diskField γ s ω) = Gf γ s ω := by
  have ch : ContinuousOn (fun z : ℂ => hat 2 (drift γ) ω.1 z.re) (points quantumStrip) :=
    ((cont_hat hb 2 _).comp Complex.continuous_re).continuousOn
  unfold S04.diskField stripShape Gf IGBlueprint.shift
  rw [chg_add γ conf_lch _ continuousOn_const, chg_add γ conf_lch _ ch, chg_eq γ conf_lch, comp_exp]
  congr 1
  have c2 : ContinuousOn (fun z => hat 2 (drift γ) ω.1 (lch z).re) (points dWin) := ch.comp conf_lch.diff.continuousOn conf_lch.maps
  rw [add_assoc, ← reg_add (loc_cont (conf_lch.corr_cont γ)) (loc_cont c2)]
  congr 1
  exact reg_congr fun z _ => by simp only [lch_re, ufn]

theorem measurable_ufn (γ : ℝ) : Measurable fun p : TwoSided × ℂ => ufn γ p.1 p.2 := by
  have h1 : Measurable (corr γ lch) := (Real.measurable_log.comp (measurable_deriv lch).norm).const_mul _
  exact (h1.comp measurable_snd).add ((measurable_hat 2 (drift γ)).comp (measurable_fst.prodMk (measurable_tau.comp measurable_snd)))

theorem meas_base (γ : ℝ) : Measurable fun ω : StripNoise => S03F1.comp dWin uncayley ω.2 + regular dWin (ufn γ ω.1) :=
  meas_add ((measurable_comp conf_unc).comp measurable_snd) ((QLE.Gb.measurable_regular (M := ufn γ) (measurable_ufn γ)).comp measurable_fst)

theorem measurable_cst {γ : ℝ} (hV : Measurable (shapePerimeter γ)) : Measurable fun p : ℝ × StripNoise => cst γ p.1 p.2 := by
  unfold cst perimeterShift
  exact (Real.measurable_log.comp ((measurable_fst.div_const _).div (hV.comp measurable_snd).ennreal_toReal)).const_mul _

theorem measurable_Gf {γ : ℝ} (hV : Measurable (shapePerimeter γ)) : Measurable fun p : ℝ × StripNoise => Gf γ p.1 p.2 :=
  meas_shift ((meas_base γ).comp measurable_snd) (measurable_cst hV)

theorem good_strip : ∀ᵐ ω ∂stripNoiseLaw, Good ω.1 := Measure.quasiMeasurePreserving_fst.ae good_ae

/-- The lateral field in the disk. -/
theorem loc_lat : LocGFF dWin (stripNoiseLaw.map fun ω => S03F1.comp dWin uncayley ω.2) := by
  refine loc_comp conf_unc measurable_snd ?_
  rw [show stripNoiseLaw.map Prod.snd = gaussField hWin latH by
    unfold stripNoiseLaw fieldSample; rw [Measure.map_snd_prod, measure_univ, one_smul]]
  exact loc_latH

theorem loc_Gf {γ s : ℝ} (hV : Measurable (shapePerimeter γ)) : LocGFF dWin (stripNoiseLaw.map (Gf γ s)) := by
  refine loc_shift (meas_base γ) ?_ ((measurable_cst hV).comp (measurable_const.prodMk measurable_id))
  exact locGFF_add (u := fun ω : StripNoise => ufn γ ω.1) ((measurable_comp conf_unc).comp measurable_snd).aemeasurable
    (fun z => (measurable_ufn γ).comp (measurable_fst.prodMk measurable_const)) (good_strip.mono fun ω h => cont_ufn γ h) loc_lat

end CriticalFK.P127
