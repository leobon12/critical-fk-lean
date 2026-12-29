import CriticalFK.P110Auto
import CriticalFK.P110Mark

/-! P110: the raw field of an auxiliary mark is a translation of the field `mk` of the marking identity, and the closed
map is an automorphism of the disk which carries the centred field to the field of the parent. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Real ComplexConjugate
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.S05

/-- Two marks in general position. -/
structure Marks (x b : ℂ) : Prop where
  hx : x ∈ boundaryCircle
  hb : b ∈ boundaryCircle
  hx1 : x ≠ 1
  hb1 : b ≠ 1
  ne : x ≠ b

variable {x b : ℂ} {γ : ℝ} {d : DiskState}

theorem Marks.im (h : Marks x b) : 0 < (mid x b).im := mid_im h.hx h.hb h.ne

theorem parent_eq (h : Marks x b) (d : DiskState) :
    EqOn (parentChart ((d, x), b)) (MoS x (mid x b)) (closure half) := by
  have hc := moS_chart h.hx (mid_norm x b) h.im
  have h1 : MoS x (mid x b) (realPt 1) = pt (x * mid x b) := by
    rw [realPt, moS_pt]; congr 1
    have : (1 : ℂ) + mid x b ≠ 0 := mo_den h.im (by simp)
    rw [Mo, Complex.ofReal_one]; field_simp; ring
  have H : ∃ f : SphereMap, ChordChart f disc (pt x) (pt b) ∧
      f (realPt 1) = pt (S04.circleFrom x (S04.turn x b / 2)) := by
    refine ⟨MoS x (mid x b), ?_, by rw [h1, mid_from]⟩
    rwa [mid_sq h.hx h.hb] at hc
  have e : parentChart ((d, x), b) = H.choose := dite_eq_left H
  rw [e]
  obtain ⟨h2, h3⟩ := H.choose_spec
  refine chart_eq h.hx (mid_norm x b) h.im ?_ (by rw [h3, mid_from])
  rw [mid_sq h.hx h.hb]; exact h2

theorem unit_apply (h : Marks x b) (d : DiskState) {w : ℂ} (hw : ‖w‖ ≤ 1) (h1 : w ≠ 1) :
    unitParentChart ((d, x), b) w = Mo x (mid x b) (uncayley w) := by
  have e : unitParentChart ((d, x), b) w = value (parentChart ((d, x), b) (pt (uncayley w))) := ite_eq_right h1
  rw [e, parent_eq h d (IGBlueprint.Lib.N11_4Tfc.pt_cl.2 (uncayley_im hw)), moS_pt]
  rfl

theorem compactify_lt {z : ℂ} (hz : z ∈ points quantumStrip) : ‖compactify z‖ < 1 ∧ uncayley (compactify z) = Complex.exp z := by
  have h1 := S06O2.conf_exp.maps hz
  exact ⟨P88.cayley_lt h1, P88.uncayley_cayley (S03F1.mem_half.1 h1).le⟩

theorem conf_chart (h : Marks x b) (d : DiskState) :
    Conf (unitParentChart ((d, x), b) ∘ compactify) quantumStrip dWin := by
  have hb := mo_bij h.hx (mid_norm x b) h.im
  have he : EqOn (unitParentChart ((d, x), b) ∘ compactify) (Mo x (mid x b) ∘ Complex.exp) (points quantumStrip) := fun z hz => by
    obtain ⟨h1, h2⟩ := compactify_lt hz
    show unitParentChart _ (compactify z) = _
    rw [unit_apply h d h1.le (P88.ne_one_of h1), h2]; rfl
  have hE := S06O2.conf_exp
  have h1 : Conf (Mo x (mid x b) ∘ Complex.exp) quantumStrip dWin := by
    refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩
    · have hz' := S03F1.mem_half.1 (hE.maps hz)
      exact ((mo_cont h.im hz'.le).comp z Complex.differentiable_exp.differentiableAt).differentiableWithinAt
    · exact hE.inj hz hw (hb.injOn (S03F1.mem_half.1 (hE.maps hz)) (S03F1.mem_half.1 (hE.maps hw)) e)
    · exact P88.mem_disk.2 (mo_lt h.hx (mid_norm x b) h.im (S03F1.mem_half.1 (hE.maps hz)))
  exact ⟨h1.diff.congr he, h1.inj.congr he.symm, h1.maps.congr he.symm⟩

theorem conf_strip : Conf (fun z => Complex.log (uncayley z)) dWin quantumStrip := S06P9.conf_log.comp P88.conf_uncayley

theorem raw_field (h : Marks x b) (d : DiskState) (y : ℂ) : auxiliaryRawField γ (((d, x), y), b) =
    chg γ quantumStrip (unitParentChart ((d, x), b) ∘ compactify) (unitField γ d) := rfl

/-- **The raw field of an auxiliary mark.** -/
theorem raw_eq (h : Marks x b) (d : DiskState) (y : ℂ) :
    ∃ t : ℝ, auxiliaryRawField γ (((d, x), y), b) = tra γ t (mk γ d.1 x b) := by
  obtain ⟨a, ha, ha'⟩ := cayley_cinv_ne h.hx1 h.hx
  obtain ⟨c, hc, hc'⟩ := cayley_cinv_ne h.hb1 h.hb
  have hac : a ≠ c := fun e => h.ne (by rw [ha, hc, e])
  have hsq := mid_sq h.hx h.hb
  have him := h.im
  have hm1 := mid_norm x b
  have hl : 0 < ((mid x b).im * (c ^ 2 + 1))⁻¹ := by positivity
  refine ⟨Real.log ((mid x b).im * (c ^ 2 + 1))⁻¹, ?_⟩
  have e1 : cinv x = a := by unfold cinv; rw [ha']; simp
  have e2 : cinv b = c := by unfold cinv; rw [hc']; simp
  have hE := S06O2.conf_exp
  have hM := S33P1.conf_mark a c
  have h1 : mk γ d.1 x b = chg γ quantumStrip (Complex.log ∘ (S33P1.markChart a c ∘ Complex.exp)) d.1 := by
    unfold mk toStrip S33P1.mv ofStrip
    rw [e1, e2, chg_comp γ hM hE, chg_comp γ S06P9.conf_log (hM.comp hE)]
  have h2 : Conf (Complex.log ∘ (S33P1.markChart a c ∘ Complex.exp)) quantumStrip quantumStrip :=
    S06P9.conf_log.comp (hM.comp hE)
  have h3 : unitField γ d = chg γ dWin (fun z => Complex.log (uncayley z)) d.1 := rfl
  rw [raw_field h, h1, h3, chg_comp γ conf_strip (conf_chart h d)]
  unfold tra
  rw [chg_comp γ h2 (conf_tra _)]
  refine SRO5.chg_congr γ d.1 fun z hz => ?_
  obtain ⟨q1, q2⟩ := compactify_lt hz
  simp only [Function.comp]
  rw [unit_apply h d q1.le (P88.ne_one_of q1), q2]
  have hz' : 0 < (Complex.exp z).im := S03F1.mem_half.1 (hE.maps hz)
  have h4 := mo_mark hac hm1 him (by rw [← ha, ← hc]; exact hsq) hz'
  rw [← ha] at h4
  rw [h4, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hl, mul_comm (Complex.exp z)]

/-- The automorphism of an auxiliary mark. -/
def mAut (h : Marks x b) (u : ℝ) : DiskAut := aut h.hx (mid_norm x b) h.im (Real.exp_pos u)

theorem mAut_one (h : Marks x b) (u : ℝ) : autMap (mAut h u) 1 = b := by
  exact (aut_one _ _ _ _).trans (mid_sq h.hx h.hb)

theorem mAut_neg (h : Marks x b) (u : ℝ) : autMap (mAut h u) (-1) = x := aut_neg_one _ _ _ _

/-- **The closed map is an automorphism of the closed disk.** -/
theorem closed_eq (h : Marks x b) (d : DiskState) (y : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    auxiliaryClosedMap γ (((d, x), y), b) z =
      autMap (mAut h (fieldGauge (auxiliaryRawField γ (((d, x), y), b)))) z := by
  set u := fieldGauge (auxiliaryRawField γ (((d, x), y), b)) with hu
  by_cases h1 : z = -1
  · rw [h1, mAut_neg]
    simp [auxiliaryClosedMap]
  by_cases h2 : z = 1
  · rw [h2, mAut_one]
    rw [show auxiliaryClosedMap γ (((d, x), y), b) 1 = auxiliaryMap γ (((d, x), y), b) 1 from ite_eq_right (by norm_num)]
    exact ite_eq_left rfl
  have e1 : auxiliaryClosedMap γ (((d, x), y), b) z = unitParentChart ((d, x), b)
      (compactify (Complex.log (uncayley z) + u)) := (ite_eq_right h1).trans (ite_eq_right h2)
  have h0 : uncayley z ≠ 0 := fun h' => h1 (by
    have h3 := congrArg S04.cayley h'
    rw [P88.cayley_uncayley h2, P88.cayley_zero] at h3
    exact h3)
  have e2 : Complex.exp (Complex.log (uncayley z) + u) = (Real.exp u : ℝ) * uncayley z := by
    rw [Complex.exp_add, Complex.exp_log h0, Complex.ofReal_exp, mul_comm]
  have him : 0 ≤ ((Real.exp u : ℝ) * uncayley z : ℂ).im := by
    rw [Complex.im_ofReal_mul]; exact mul_nonneg (Real.exp_pos u).le (uncayley_im hz)
  have e3 : compactify (Complex.log (uncayley z) + u) = S04.cayley ((Real.exp u : ℝ) * uncayley z) := by
    unfold compactify; rw [e2]
  have hw : ((Real.exp u : ℝ) * uncayley z : ℂ) + Complex.I ≠ 0 := fun h' => by
    have := congrArg Complex.im h'
    rw [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith
  have h4 : S04.cayley ((Real.exp u : ℝ) * uncayley z) ≠ 1 := fun h' => by
    unfold S04.cayley at h'
    rw [div_eq_one_iff_eq hw] at h'
    have h5 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h'
    simp at h5
  have h5 : ‖S04.cayley ((Real.exp u : ℝ) * uncayley z)‖ ≤ 1 := by
    unfold S04.cayley
    rw [norm_div, div_le_one (norm_pos_iff.2 hw), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  rw [e1, e3, unit_apply h d h5 h4, P88.uncayley_cayley him]
  exact (aut_apply _ _ _ _ hz h2).symm

/-- **The centred field in the disk** is the field of the parent after the automorphism. -/
theorem field_eq (h : Marks x b) (d : DiskState) (y : ℂ) (u : ℝ) :
    unitField γ (diskState γ (tra γ u (auxiliaryRawField γ (((d, x), y), b)))) = autField γ (mAut h u) (unitField γ d) := by
  have h3 : unitField γ d = chg γ dWin (fun z => Complex.log (uncayley z)) d.1 := rfl
  have h1 : unitField γ (diskState γ (tra γ u (auxiliaryRawField γ (((d, x), y), b)))) =
      chg γ dWin (fun z => Complex.log (uncayley z)) (tra γ u (auxiliaryRawField γ (((d, x), y), b))) := rfl
  have c1 := conf_chart h d
  have c2 := conf_tra u
  rw [h1, raw_field h]
  unfold tra autField
  rw [chg_comp γ c1 c2, chg_comp γ (c1.comp c2) conf_strip]
  refine SRO5.chg_congr γ (unitField γ d) fun z hz => ?_
  have hz' := P88.mem_disk.1 hz
  have h2 : z ≠ 1 := P88.ne_one_of hz'
  have hs := conf_strip.maps hz
  obtain ⟨q1, q2⟩ := compactify_lt (c2.maps hs)
  have h0 : uncayley z ≠ 0 := fun h' => by
    have : 0 < (uncayley z).im := S03F1.mem_half.1 (P88.conf_uncayley.maps hz)
    rw [h'] at this; simp at this
  simp only [Function.comp] at q1 q2 ⊢
  rw [unit_apply h d q1.le (P88.ne_one_of q1), q2, Complex.exp_add, Complex.exp_log h0, ← Complex.ofReal_exp, mul_comm]
  exact (aut_apply _ _ _ _ hz'.le h2).symm

end CriticalFK.P110
