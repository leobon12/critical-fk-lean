import CriticalFK.P156Kernel
import CriticalFK.F04CauchyCharacteristic

/-! The Laplace transform `phi (l^2)` of the area of the critical disk of perimeter `l`
(area `l^2 / E`, `E` exponential), and the function `gk s = phi s / s`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P158

/-- `E exp (-s / E)`, `E` exponential of rate one; the argument is the SQUARE of the perimeter. -/
def phi (s : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-u - s / u)

/-- Gaussian mixture. -/
def gk (b s : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), Real.exp (-(v * s) - b / v)

lemma int_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
  simpa using integrableOn_exp_neg_Ioi 0

lemma integral_exp : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := by
  simpa using integral_exp_neg_Ioi_zero

lemma meas_e (s : ℝ) : Measurable fun u : ℝ => Real.exp (-u - s / u) := by fun_prop

lemma phi_int {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (fun u : ℝ => Real.exp (-u - s / u)) (Ioi 0) := by
  refine int_exp.mono' (meas_e s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (by have := div_nonneg hs (le_of_lt hu); linarith)

lemma phi_zero : phi 0 = 1 := by
  rw [← integral_exp]; simp only [phi, zero_div, sub_zero]

lemma phi_anti {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : phi t ≤ phi s := by
  refine setIntegral_mono_on (phi_int (hs.trans h)) (phi_int hs) measurableSet_Ioi fun u hu => ?_
  exact Real.exp_le_exp.2 (by have := div_le_div_of_nonneg_right h (le_of_lt hu); linarith)

lemma phi_le_one {s : ℝ} (hs : 0 ≤ s) : phi s ≤ 1 := by
  rw [← phi_zero]; exact phi_anti le_rfl hs

lemma phi_pos {s : ℝ} (hs : 0 ≤ s) : 0 < phi s := by
  unfold phi
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun u => (Real.exp_pos _).le) (phi_int hs)]
  have : Function.support (fun u : ℝ => Real.exp (-u - s / u)) = univ :=
    eq_univ_of_forall fun u => (Real.exp_pos _).ne'
  rw [this, univ_inter]; simp

lemma phi_cont : ContinuousOn phi (Ici 0) := by
  refine continuousOn_of_dominated (bound := fun u => Real.exp (-u))
    (fun s _ => (meas_e s).aestronglyMeasurable) (fun s hs => ?_) int_exp (.of_forall fun u => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by have := div_nonneg (show (0:ℝ) ≤ s from hs) (le_of_lt hu); linarith)
  · fun_prop

/-- A bound near zero. -/
lemma phi_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → 1 - phi s ≤ C * s ^ (3 / 4 : ℝ) := by
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((1 / 4 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num)
  refine ⟨∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((1 / 4 : ℝ) - 1), setIntegral_nonneg
    measurableSet_Ioi fun u hu => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hu) _),
    fun s hs => ?_⟩
  have e0 : 1 - phi s = ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - Real.exp (-u - s / u)) := by
    rw [integral_sub int_exp (phi_int hs), integral_exp]; rfl
  rw [e0, ← integral_mul_const]
  refine setIntegral_mono_on (int_exp.sub (phi_int hs)) (hi.mul_const _) measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  have e : Real.exp (-u) - Real.exp (-u - s / u) = Real.exp (-u) * (1 - Real.exp (-(s / u))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have ha : 0 ≤ s / u := div_nonneg hs hu0.le
  have h1 : 1 - Real.exp (-(s / u)) ≤ (s / u) ^ (3 / 4 : ℝ) := by
    rcases le_total (s / u) 1 with h | h
    · calc 1 - Real.exp (-(s / u)) ≤ s / u := by linarith [Real.add_one_le_exp (-(s / u))]
        _ = (s / u) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' ha h (by norm_num) (by norm_num)
    · calc 1 - Real.exp (-(s / u)) ≤ 1 := by linarith [Real.exp_pos (-(s / u))]
        _ ≤ _ := Real.one_le_rpow h (by norm_num)
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (Real.exp_pos _).le
  rw [Real.div_rpow hs hu0.le, show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num, Real.rpow_neg hu0.le]
  ring

/-! ### The mixture -/

lemma int_mix {s : ℝ} (hs : 0 < s) : IntegrableOn (fun v : ℝ => Real.exp (-(v * s))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  refine this.congr_fun (fun v _ => ?_) measurableSet_Ioi
  change Real.exp (-s * v) = Real.exp (-(v * s)); ring_nf

lemma integral_mix {s : ℝ} (hs : 0 < s) : ∫ v in Ioi (0 : ℝ), Real.exp (-(v * s)) = 1 / s := by
  have := integral_exp_mul_Ioi (a := -s) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at this
  rw [neg_div_neg_eq] at this
  rw [← this]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring_nf

lemma gk_int {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    IntegrableOn (fun v : ℝ => Real.exp (-(v * s) - b / v)) (Ioi 0) := by
  refine (int_mix hs).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (by have := div_nonneg hb (le_of_lt hv); linarith)

lemma gk_zero {s : ℝ} (hs : 0 < s) : gk 0 s = 1 / s := by
  rw [← integral_mix hs]; simp [gk]

/-- `gk 1 s = phi s / s`. -/
lemma phi_eq {s : ℝ} (hs : 0 < s) : phi s = s * gk 1 s := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u - s / u)) 0 hs
  rw [mul_zero] at h
  unfold phi gk
  have e : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x) - s / (s * x)) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-(v * s) - 1 / v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have : v ≠ 0 := ne_of_gt hv
    change Real.exp _ = Real.exp _
    congr 1; field_simp
  rw [← e, h, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']

lemma gk_eq {s : ℝ} (hs : 0 < s) : gk 1 s = phi s / s := by rw [phi_eq hs]; field_simp

lemma gk_pos {s : ℝ} (hs : 0 < s) : 0 < gk 1 s := by
  rw [gk_eq hs]; exact div_pos (phi_pos hs.le) hs

lemma gk_le {s : ℝ} (hs : 0 < s) : gk 1 s ≤ 1 / s := by
  rw [gk_eq hs]; gcongr; exact phi_le_one hs.le

lemma gk_anti {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : gk 1 t ≤ gk 1 s := by
  refine setIntegral_mono_on (gk_int zero_le_one (hs.trans_le h)) (gk_int zero_le_one hs)
    measurableSet_Ioi fun v hv => ?_
  exact Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left h (le_of_lt hv); linarith)

lemma gk_cont : ContinuousOn (gk 1) (Ioi 0) :=
  ((phi_cont.mono Ioi_subset_Ici_self).div continuousOn_id fun _ hs => ne_of_gt hs).congr
    fun _ hs => gk_eq hs

/-- The difference of two values. -/
lemma gk_diff {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) : gk 1 s - gk 1 (s + r) ≤ r / s ^ 2 := by
  have hi : IntegrableOn (fun v : ℝ => v ^ ((2 : ℝ) - 1) * Real.exp (-(s * v))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := s) (by norm_num) (by norm_num) hs
    refine this.congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; norm_num
  have hv := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := s) (by norm_num) hs
  have h2 : Real.Gamma 2 = 1 := by simp
  rw [h2, mul_one] at hv
  have e : r / s ^ 2 = ∫ v in Ioi (0 : ℝ), r * (v ^ ((2 : ℝ) - 1) * Real.exp (-(s * v))) := by
    rw [integral_const_mul, hv]; norm_num; field_simp
  rw [e, gk, gk, ← integral_sub (gk_int zero_le_one hs) (gk_int zero_le_one (by linarith))]
  refine setIntegral_mono_on ((gk_int zero_le_one hs).sub (gk_int zero_le_one (by linarith)))
    (hi.const_mul r) measurableSet_Ioi fun v hv => ?_
  have hv0 : (0 : ℝ) < v := hv
  have e1 : Real.exp (-(v * s) - 1 / v) - Real.exp (-(v * (s + r)) - 1 / v) =
      Real.exp (-(s * v)) * (Real.exp (-(1 / v)) * (1 - Real.exp (-(v * r)))) := by
    simp only [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(1 / v)) ≤ 1 := Real.exp_le_one_iff.2 (by have := one_div_pos.2 hv0; linarith)
  have h4 : 1 - Real.exp (-(v * r)) ≤ v * r := by linarith [Real.add_one_le_exp (-(v * r))]
  have h5 : 0 ≤ 1 - Real.exp (-(v * r)) := by
    have := Real.exp_le_one_iff.2 (show -(v * r) ≤ 0 by have := mul_nonneg hv0.le hr; linarith)
    linarith
  rw [e1, show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
  calc _ ≤ Real.exp (-(s * v)) * (1 * (v * r)) := by gcongr
    _ = _ := by ring

end CriticalFK.P158
