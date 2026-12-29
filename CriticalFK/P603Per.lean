import CriticalFK.P603Palm
import CriticalFK.P603Strip

/-! P603, the perimeter: scaling for every field; the perimeter of a disk field seen from a mark, and turned, is the length of the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.S04

attribute [local irreducible] chg

variable {γ : ℝ}

/-- The unit of length. -/
def kb (γ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (boundaryScale γ) * (ENNReal.ofReal (gap γ))⁻¹

theorem perim_ML (hγ : γ ≠ 2) (h : PField) : perim γ h = kb γ * ML γ h univ := by
  have mE : Measurable fun x : ℝ => Complex.exp (Complex.I * x) := (continuous_E.comp Complex.continuous_ofReal).measurable
  unfold perim circleLen boundaryInitial boundaryBelow
  rw [ite_eq_right hγ, Measure.smul_apply, Measure.map_apply mE MeasurableSet.univ, preimage_univ, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rfl

theorem measurable_perim (hγ : γ ≠ 2) : Measurable fun h : PField => perim γ h := by
  simp only [perim_ML hγ]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_ML γ)).const_mul _

theorem ML_zero {h : PField} (H : ¬GoodL γ h) : ML γ h = 0 := by
  have : ¬∃ μ, QuantumZipper.IsVagueLimitOnR Jc (edgeSeq γ (slabF γ h)) μ := fun hc => H (by
    unfold GoodL ML edgeLen
    rw [dite_eq_left hc]; exact hc.choose_spec)
  unfold ML edgeLen
  rw [dite_eq_right this]

/-- The scaling holds for every field. -/
theorem ML_shift (γ : ℝ) (h : PField) (a : ℝ) : ML γ (IGBlueprint.shift h a) = ex (γ / 2 * a) • ML γ h := by
  by_cases H : GoodL γ h
  · exact (good_shift H a).2
  · have H' : ¬GoodL γ (IGBlueprint.shift h a) := fun h1 => H (by
      have := (good_shift h1 (-a)).1
      rwa [shift_back] at this)
    rw [ML_zero H, ML_zero H', smul_zero]

theorem perim_shift (hγ : γ ≠ 2) (h : PField) (a : ℝ) : perim γ (IGBlueprint.shift h a) = ex (γ / 2 * a) * perim γ h := by
  rw [perim_ML hγ, perim_ML hγ, ML_shift, Measure.smul_apply, smul_eq_mul, mul_left_comm]

/-- The perimeter as a real number. -/
def Pr (γ : ℝ) (h : PField) : ℝ := (perim γ h).toReal
theorem Pr_nonneg (h : PField) : 0 ≤ Pr γ h := ENNReal.toReal_nonneg
theorem measurable_Pr (hγ : γ ≠ 2) : Measurable (Pr γ) := (measurable_perim hγ).ennreal_toReal
theorem Pr_shift (hγ : γ ≠ 2) (h : PField) (a : ℝ) : Pr γ (IGBlueprint.shift h a) = Real.exp (γ / 2 * a) * Pr γ h := by
  unfold Pr
  rw [perim_shift hγ, ENNReal.toReal_mul]
  congr 1
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

theorem withPerim_shift (hγ : γ ≠ 2) (h0 : γ ≠ 0) {h : PField} (hp : 0 < Pr γ h) {l : ℝ} (hl : 0 < l) (a : ℝ) :
    withPerim γ l (IGBlueprint.shift h a) = withPerim γ l h := by
  unfold withPerim
  rw [show (perim γ (IGBlueprint.shift h a)).toReal = Real.exp (γ / 2 * a) * Pr γ h from Pr_shift hγ h a, shift_shift',
    show (perim γ h).toReal = Pr γ h from rfl]
  congr 1
  rw [Real.log_div hl.ne' (by positivity), Real.log_div hl.ne' hp.ne', Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  field_simp; ring

theorem measurable_withPerim (hγ : γ ≠ 2) (l : ℝ) : Measurable (withPerim γ l) :=
  measurable_shift2.comp (measurable_id.prodMk ((((measurable_const.div (measurable_Pr hγ)).log).const_mul _)))

/-! ## Disk fields -/

theorem LM_moved (hγ : Subcritical γ) {k : HField} (H : P104.Fine γ k) (g : DiskAut) : P104.LM γ (P88.moved γ g k) univ = P104.LM γ k univ := by
  have h := congrArg (fun μ : Measure ℂ => μ univ) (P104.LM_cov hγ H g)
  simpa only [Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ] using h

theorem moved_fine (hγ : Subcritical γ) {k : HField} (H : P104.Fine γ k) (g : DiskAut) : P104.Fine γ (P88.moved γ g k) :=
  H.onto (P90.sub_mem hγ) (P104.act_onto g)

/-- A disk field, moved by an automorphism of the disk. -/
theorem unc_moved (γ : ℝ) (g : DiskAut) (k : HField) {f : ℂ → ℂ} (hf : EqOn f (autMap g) (points pWin)) (hc : Conf f pWin dWin) :
    chg γ pWin uncayley (P88.moved γ g k) = chg γ pWin (fun u => uncayley (f u)) k := by
  unfold P88.moved
  rw [chg_comp γ (P88.conf_act g) P625.conf_unc_p]
  refine S03S2.chg_congr' γ (fun u hu => ?_) k
  show uncayley (autMap g (S04.cayley (uncayley u))) = uncayley (f u)
  rw [P88.cayley_uncayley (P88.ne_one_of (mem_p.1 hu).2), hf hu]

/-- The field seen from a mark is the disk field in the chart of an automorphism. -/
theorem Tm_unc (γ : ℝ) (k : HField) {w : ℂ} (hw : 0 < w.im) : ∃ g : DiskAut, Tm γ (k, w) = chg γ pWin uncayley (P88.moved γ g k) := by
  have hz : ‖S04.cayley w‖ < 1 := P88.mem_disk.1 (P88.conf_cayley.maps hw)
  refine ⟨P607.fromPoint _ hz, ?_⟩
  rw [unc_moved γ _ k (f := rootMap (S04.cayley w)) (fun u _ => (P607.fromPoint_map hz u).symm)
    (P607.conf_rootMap hz)]
  unfold Tm
  simp only [sw_eq hw]
  refine S03S2.chg_congr' γ (fun u hu => ?_) k
  show _ = uncayley (rootMap (S04.cayley w) u)
  rw [chart_id hz (mem_p.1 hu).2, P88.uncayley_cayley (le_of_lt hw)]

theorem perim_Tm (hγ : Subcritical γ) {k : HField} (H : P104.Fine γ k) {w : ℂ} (hw : 0 < w.im) : perim γ (Tm γ (k, w)) = P104.LM γ k univ := by
  obtain ⟨g, hg⟩ := Tm_unc γ k hw
  rw [hg]
  show circleLen γ _ univ = _
  rw [P601.below_circle_half hγ (moved_fine hγ H g), LM_moved hγ H]

/-- Turned by any angle. -/
theorem perim_turn_Tm (hγ : Subcritical γ) {k : HField} (H : P104.Fine γ k) {w : ℂ} (hw : 0 < w.im) (θ : ℝ) :
    perim γ (turnBy γ θ (Tm γ (k, w))) = P104.LM γ k univ := by
  obtain ⟨g, hg⟩ := Tm_unc γ k hw
  have hc : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let r : DiskAut := ⟨(0, Complex.exp (θ * Complex.I)), by simp, hc⟩
  have hr : ∀ u, autMap r u = Complex.exp (θ * Complex.I) * u := fun u => by simp [autMap, r]
  have hcf : Conf (fun u => Complex.exp (θ * Complex.I) * u) pWin pWin := conf_rot hc
  rw [hg]
  unfold turnBy
  rw [chg_comp γ P625.conf_unc_p hcf]
  have e := unc_moved γ r (P88.moved γ g k) (f := fun u => Complex.exp (θ * Complex.I) * u) (fun u _ => (hr u).symm)
    ⟨hcf.diff, hcf.inj, fun u hu => p_le_d (hcf.maps hu)⟩
  show perim γ (chg γ pWin (fun u => uncayley (Complex.exp (θ * Complex.I) * u)) (P88.moved γ g k)) = _
  rw [← e]
  show circleLen γ _ univ = _
  rw [P601.below_circle_half hγ (moved_fine hγ (moved_fine hγ H g) r), LM_moved hγ (moved_fine hγ H g), LM_moved hγ H]

/-! ## The samples -/

theorem Xw_fine (hγ : Subcritical γ) : ∀ᵐ ω ∂stripNoiseLaw, P104.Fine γ (Xw γ ω) := by
  refine tilt_ae hγ ?_
  filter_upwards [ae_sample hγ (P601.below_ready hγ 1)] with ω h1
  have h2 : P104.Fine γ (P601.halfOf γ _) := h1.2.1
  rw [sm_field hγ] at h2
  exact (P104.fine_shift (P90.sub_mem hγ) _ _).1 h2

theorem LM_sample (hγ : Subcritical γ) {l : ℝ} (hl : 0 < l) : ∀ᵐ ω ∂diskTilt γ,
    P104.Fine γ (IGBlueprint.shift (Xw γ ω) (ms γ l ω)) ∧ P104.LM γ (IGBlueprint.shift (Xw γ ω) (ms γ l ω)) univ = ENNReal.ofReal l := by
  filter_upwards [ae_sample hγ (P601.below_ready hγ l), ae_sample hγ (P91.diskLaw_good hγ hl)] with ω h1 h4
  have h2 : P104.Fine γ (P601.halfOf γ _) := h1.2.1
  have h3 := P104.state_len hγ h1.2.1
  rw [← h1.1] at h3
  have h5 : P104.LM γ (P601.halfOf γ (sm γ l ω)) univ = ENNReal.ofReal l := by
    show P104.LM γ (Anc6.ofStrip γ _) univ = _
    rw [← h3]; exact h4.2.1
  rw [sm_field hγ] at h2 h5
  exact ⟨h2, h5⟩

/-- The perimeter of the disk of perimeter `l`, seen from any mark. -/
theorem Xw_perim (hγ : Subcritical γ) {l : ℝ} (hl : 0 < l) : ∀ᵐ ω ∂stripNoiseLaw, ∀ w : ℂ, 0 < w.im →
    Pr γ (Tm γ (Xw γ ω, w)) = l * Real.exp (-(γ / 2 * ms γ l ω)) := by
  refine tilt_ae hγ ?_
  filter_upwards [LM_sample hγ hl] with ω h1 w hw
  have h6 := perim_Tm hγ h1.1 hw
  have h7 : Tm γ (IGBlueprint.shift (Xw γ ω) (ms γ l ω), w) = IGBlueprint.shift (Tm γ (Xw γ ω, w)) (ms γ l ω) :=
    S08J.chg_shift (conf_rootH (sw_im w)) _ _
  rw [h1.2, h7] at h6
  have h8 := Pr_shift hγ.2.ne (Tm γ (Xw γ ω, w)) (ms γ l ω)
  have h9 : Pr γ (IGBlueprint.shift (Tm γ (Xw γ ω, w)) (ms γ l ω)) = l := by unfold Pr; rw [h6, ENNReal.toReal_ofReal hl.le]
  rw [h9] at h8
  rw [Real.exp_neg, eq_mul_inv_iff_mul_eq₀ (Real.exp_pos _).ne', mul_comm]
  exact h8.symm

end CriticalFK.P603
