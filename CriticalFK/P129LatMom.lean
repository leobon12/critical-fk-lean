import CriticalFK.P129Fun
import CriticalFK.P129Noise
import CriticalFK.P129Kernels
import MoT.S03TW
import MoT.S03F3M
import MoT.S08LA
import CriticalFK.P97Local

/-! Moments of the functional of the lateral field in the exponential chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

/-- The full disk. -/
abbrev Vb : Window := ballW ((1 / 2 : ℝ) : ℂ) (19 / 10)

theorem Vw_Vb : points Vw ∪ onLine Jw ⊆ points Vb := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact hz.1
  · exact S03A9A.real_ball.2 hx
theorem Vw_le_Vb : Vw ≤ Vb := fun _ hz => hz.1

theorem Vb_bdd : points Vb ⊆ Metric.closedBall 0 3 := fun z hz => by
  have h1 : dist z ((1 / 2 : ℝ) : ℂ) < 19 / 10 := hz
  have h2 : dist ((1 / 2 : ℝ) : ℂ) 0 = 1 / 2 := by rw [dist_zero_right, Complex.norm_real]; norm_num
  exact (dist_triangle z _ 0).trans (by linarith)

theorem Vb_dist {z w : ℂ} (hz : z ∈ points Vb) (hw : w ∈ points Vb) : ‖z - w‖ ≤ 4 := by
  have h1 : dist z ((1 / 2 : ℝ) : ℂ) < 19 / 10 := hz
  have h2 : dist w ((1 / 2 : ℝ) : ℂ) < 19 / 10 := hw
  rw [← dist_eq_norm]
  exact (dist_triangle_right z w _).trans (by linarith)

theorem Vb_star {z : ℂ} (hz : z ∈ points Vb) : star z ∈ points Vb := by
  have h1 : dist z ((1 / 2 : ℝ) : ℂ) < 19 / 10 := hz
  show dist (star z) ((1 / 2 : ℝ) : ℂ) < 19 / 10
  rw [dist_eq_norm] at h1 ⊢
  rwa [show star z - ((1 / 2 : ℝ) : ℂ) = star (z - ((1 / 2 : ℝ) : ℂ)) by simp, norm_star]

/-- The difference of the kernels. -/
def dK (z w : ℂ) : ℝ := -Real.log ‖shc (z - w)‖ + -Real.log ‖shc (z - star w)‖ + (|z.re| + |w.re|) + -(2 * Real.log 4)

theorem dK_expn : HasExpn Vb dK := by
  obtain ⟨h1, h2⟩ := hasExpn_shc (V := Vb) (x := 1 / 2) subset_rfl
  exact ((h1.neg.add h2.neg).add (hasExpn_bdd (f := fun z => |z.re|) Complex.continuous_re.abs Vb_bdd)).add (hasExpn_const _)

theorem posLog_exp (z : ℂ) : 2 * Real.posLog ‖Complex.exp z‖ - z.re = |z.re| := by
  rw [Complex.norm_exp, Real.posLog, Real.log_exp]
  rcases le_total 0 z.re with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

theorem kernel_exp {z w : ℂ} (hz : z ∈ points Vw) (hw : w ∈ points Vw) (hzw : z ≠ w) :
    S03F1.pinKer S03F1.kerH S03F1.semi (Complex.exp z) (Complex.exp w) = pinnedKernel z w + dK z w := by
  have hz' := Vw_le_Vb hz
  have hw' := Vw_le_Vb hw
  have hne : z ≠ star w := fun h => by
    have h1 := (Vw_im hz).1
    have h2 := (Vw_im hw).1
    have h3 := congrArg Complex.im h
    have : (star w).im = -w.im := Complex.conj_im w
    linarith
  have es : star (Complex.exp w) = Complex.exp (star w) := (Complex.exp_conj w).symm
  have hsr : (star w).re = w.re := Complex.conj_re w
  have n4 : ∀ u ∈ points Vb, max 4 ‖u‖ = 4 := fun u hu => by
    have := mem_closedBall_zero_iff.1 (Vb_bdd hu)
    exact max_eq_left (by linarith)
  have p1 := posLog_exp z
  have p2 := posLog_exp w
  rw [S03F1.pinKer_semi, S03F1.kerH, es, log_exp_sub hzw (Vb_dist hz' hw'), log_exp_sub hne (Vb_dist hz' (Vb_star hw')), pinnedKernel,
    S03F1.kerH, n4 z hz', n4 w hw', dK, hsr]
  linarith

theorem ker_pinned : S03F1.Ker hWin pinnedKernel := by
  have e : pinnedKernel = fun z w : ℂ => S03F1.kerH z w + 2 * P95.lm z + 2 * P95.lm w + -(2 * Real.log 4) := by
    funext z w; simp only [pinnedKernel, P95.lm]; ring
  rw [e]
  exact P97.ker_add (S03F1.ker_kerH hWin) (continuous_const.mul P95.continuous_lm) _

/-! ### Charts of locally free fields -/

theorem reg_cancel (g : Fld Vw) {f : ℂ → ℝ} (hf : ContinuousOn f (points Vw)) :
    g = g + regular Vw f + regular Vw fun z => -f z := by
  have h1 : regular Vw (fun z => f z + -f z) = regular Vw f + regular Vw (fun z => -f z) :=
    S03S2.reg_add (W := Vw) (S03S2.loc_cont hf) (S03S2.loc_cont hf.neg)
  have e : (fun z => f z + -f z) = fun _ => (0 : ℝ) := funext fun z => add_neg_cancel _
  rw [add_assoc, ← h1, e]
  refine S03S2.fext fun φ => ?_
  show _ = g φ + regular Vw (fun _ => (0 : ℝ)) φ
  rw [S03S2.reg_apply (continuousOn_const.locallyIntegrableOn Vw.isOpen.measurableSet)]; simp

theorem comp_local {A σ : ℝ} (hs : 0 < A * σ) (hσ : σ * σ = 1) {μ : Measure HField} [IsProbabilityMeasure μ] (L : LocGFF hWin μ)
    (E : LocGFFEdge hWin {0}ᶜ μ) : LocGFF Vw (μ.map (S03F1.comp Vw (ec A σ))) ∧ LocGFFEdge Vw Jw (μ.map (S03F1.comp Vw (ec A σ))) := by
  have hf := ec_conf hs hσ
  have mc := measurable_chg 1 hf
  have hne : ∀ z, deriv (ec A σ) z ≠ 0 := fun z => by
    have hA : A ≠ 0 := fun h => by simp [h] at hs
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hs
    rw [ec_deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hσ0) (mul_ne_zero (Complex.ofReal_ne_zero.2 hA) (Complex.exp_ne_zero _))
  have hcc : Continuous (corr 1 (ec A σ)) := by
    unfold corr
    refine continuous_const.mul (Continuous.log ?_ fun z => norm_ne_zero_iff.2 (hne z))
    have : deriv (ec A σ) = fun z => σ * ec A σ z := funext ec_deriv
    rw [this]; unfold ec; fun_prop
  have e : (S03F1.comp Vw (ec A σ) : HField → Fld Vw) = fun h => chg 1 Vw (ec A σ) h + regular Vw fun z => -corr 1 (ec A σ) z := by
    funext h
    rw [S03S2.chg_eq 1 hf h]
    exact reg_cancel _ hcc.continuousOn
  rw [e]
  exact ⟨S03S2.locGFF_add mc.aemeasurable (fun _ => measurable_const) (ae_of_all _ fun _ => hcc.neg.continuousOn) (S03S2.locGFF_chg 1 hf L),
    S03S2.locGFFEdge_add Vw_flat.1 mc.aemeasurable (fun _ => measurable_const) (ae_of_all _ fun _ => hcc.neg.continuousOn)
      (S03S2.locGFFEdge_chg 1 S08L.flat_zero (ecCollar hs hσ).edge_chart E)⟩

theorem ec_one : ec 1 1 = Complex.exp := by funext z; simp [ec]
theorem exp_conf : Conf Complex.exp Vw hWin := by
  have := ec_conf (A := 1) (σ := 1) (by norm_num) (by norm_num); rwa [ec_one] at this
theorem exp_local {μ : Measure HField} [IsProbabilityMeasure μ] (L : LocGFF hWin μ) (E : LocGFFEdge hWin {0}ᶜ μ) :
    LocGFF Vw (μ.map (S03F1.comp Vw Complex.exp)) ∧ LocGFFEdge Vw Jw (μ.map (S03F1.comp Vw Complex.exp)) := by
  have := comp_local (A := 1) (σ := 1) (by norm_num) (by norm_num) L E; rwa [ec_one] at this

/-- The kernel of the lateral field is the same in all exponential charts. -/
theorem latH_ec {A σ : ℝ} (hs : 0 < A * σ) (hσ : σ * σ = 1) {z w : ℂ} (hz : z ∈ points Vw) (hw : w ∈ points Vw) (hzw : z ≠ w) :
    latH (ec A σ z) (ec A σ w) = latH (Complex.exp z) (Complex.exp w) := by
  have hA : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by simp [h] at hs
  have hi := exp_conf.inj
  have h1 : Complex.exp z ≠ Complex.exp w := fun h => hzw (hi hz hw h)
  have h2 := (S03F3.half_ne (exp_conf.maps hz) (exp_conf.maps hw)).2
  have hz0 := Complex.exp_ne_zero z
  have hw0 := Complex.exp_ne_zero w
  have est : ∀ u : ℂ, star (ec A σ u) = (A : ℂ) * Complex.exp ((σ : ℂ) * star u) := fun u => by
    unfold ec
    rw [star_mul']
    congr 1
    · exact Complex.conj_ofReal A
    · rw [show star (Complex.exp ((σ : ℂ) * u)) = Complex.exp (star ((σ : ℂ) * u)) from (Complex.exp_conj _).symm, star_mul']
      congr 2; exact Complex.conj_ofReal σ
  have es : star (Complex.exp w) = Complex.exp (star w) := (Complex.exp_conj w).symm
  rw [es] at h2
  rw [S03F3.latH_split, S03F3.latH_split, est, es]
  unfold ec
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [Complex.ofReal_one, one_mul]
    rw [S03F3.latC_smul hA hz0 h1, S03F3.latC_smul hA hz0 h2]
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, Complex.exp_neg]
    rw [S03F3.latC_smul hA (inv_ne_zero hz0) (inv_injective.ne h1), S03F3.latC_smul hA (inv_ne_zero hz0) (inv_injective.ne h2),
      S03F3.latC_inv hz0 hw0 h1, S03F3.latC_inv hz0 (Complex.exp_ne_zero _) h2]

abbrev latLaw : Measure HField := gaussField hWin latH
theorem lat_gauss : S03F1.IsGauss hWin latH latLaw id := S03F3.gauss_self S03F3.latH_exists
instance : IsProbabilityMeasure latLaw := lat_gauss.prob

/-- All charts give the same law. -/
theorem law_ec {A σ : ℝ} (hs : 0 < A * σ) (hσ : σ * σ = 1) :
    latLaw.map (S03F1.comp Vw (ec A σ)) = latLaw.map (S03F1.comp Vw Complex.exp) := by
  have h1 := S03F3.comp_gauss (K' := fun z w => latH (Complex.exp z) (Complex.exp w)) (ec_conf hs hσ)
    (fun z hz w hw _ _ h => latH_ec hs hσ hz hw h) lat_gauss
  have h2 := S03F3.comp_gauss (K' := fun z w => latH (Complex.exp z) (Complex.exp w)) exp_conf (fun _ _ _ _ _ _ _ => rfl) lat_gauss
  exact h1.map_eq.trans h2.map_eq.symm

end CriticalFK.P129
