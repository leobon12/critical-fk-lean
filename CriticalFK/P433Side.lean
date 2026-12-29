import CriticalFK.P433Half
import CriticalFK.P433Bead
import CriticalFK.P433Couple
import MoT.SRO3A

/-! P433, part S: a Brownian motion with drift on one side of the half-plane: length and area are at most those of a bead, on the event
that the path is seen from its maximum; hence their small moments. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open MoT.S24N15A (GoodMax unlin argF)
open MoT.S04L4 (dil)
open MoT.S04C1 (swap)
open MoT.S06O2 (GoodTwo)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η a : ℝ}

theorem measurable_rd {Ω : Type} [MeasurableSpace Ω] {f : Ω → C(ℝ, ℝ)} (hf : Measurable f) {Y : Ω → HField} (hY : Measurable Y) :
    Measurable fun ω => rd η (f ω) (Y ω) :=
  S03S2.meas_add hY (S03S2.meas_reg_cont (fun z => (S03S2.meas_path hf (Real.log ‖z‖)).sub_const (Q η * Real.log ‖z‖))
    fun ω => (cont_path (f ω)).sub (continuousOn_const.mul (S24N15A.cont_lg le_rfl)))

theorem measurable_ln {B : Set ℝ} (hB : MeasurableSet B) : Measurable fun k : HField => ln η k B :=
  (Measure.measurable_coe hB).comp (P285.measurable_lenM η)

theorem measurable_ar {B : Set ℂ} (hB : MeasurableSet B) : Measurable fun k : HField => ar η k B := by
  have h : Measurable fun k : HField => (S04.stripArea η (chg η quantumStrip Complex.exp k)) (Complex.exp ⁻¹' B) :=
    (Measure.measurable_coe (Complex.continuous_exp.measurable hB)).comp ((P99.measurable_stripArea η).comp (measurable_chg η S06O2.conf_exp))
  have e : (fun k : HField => ar η k B) = fun k => (S04.stripArea η (chg η quantumStrip Complex.exp k)) (Complex.exp ⁻¹' B) := by
    funext k
    rw [ar, Measure.map_apply Complex.continuous_exp.measurable hB]
  rw [e]; exact h

/-- One side: the path is at most a constant plus a translate. -/
theorem gen_len (hη : η ∈ Ioo (0 : ℝ) 2) {P h : ℝ → ℝ} (hP : Continuous P) (hh : Continuous h) {Y : HField} (H : LG η Y) {M T : ℝ}
    {B : Set ℝ} (hB : MeasurableSet B) (e : ∀ x ∈ B, P (Real.log |x|) = M + h (Real.log |x| + T)) :
    ln η (rd η P Y) B ≤ ENNReal.ofReal (Real.exp (η / 2 * M)) * ln η (rd η h (dil hWin (-T) Y)) univ := by
  have c1 : Continuous fun s => M + h (s + T) := by fun_prop
  refine (rd_len_le hη hP c1 H (c := 0) hB fun x hx => by rw [e x hx, add_zero]).trans ?_
  rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  refine (measure_mono (subset_univ B)).trans ?_
  have h1 := congrArg (fun μ : Measure ℝ => μ univ) (rd_len_dil hη c1 H (-T))
  simp only [neg_add_cancel_right] at h1
  have hm : Measurable fun x : ℝ => Real.exp (- -T) * x := by fun_prop
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at h1
  rw [← h1]
  exact rd_len_le hη (by fun_prop) hh (H.dil hη _) MeasurableSet.univ fun x _ => by linarith

theorem gen_area (hη : η ∈ Ioo (0 : ℝ) 2) {P h : ℝ → ℝ} (hP : Continuous P) (hh : Continuous h) {Y : HField} (H : LG η Y) {M T : ℝ}
    {B : Set ℂ} (hB : MeasurableSet B) (e : ∀ x ∈ B, P (Real.log ‖x‖) = M + h (Real.log ‖x‖ + T)) :
    ar η (rd η P Y) B ≤ ENNReal.ofReal (Real.exp (η * M)) * ar η (rd η h (dil hWin (-T) Y)) univ := by
  have c1 : Continuous fun s => M + h (s + T) := by fun_prop
  refine (rd_area_le hη hP c1 H (c := 0) hB fun x hx => by rw [e x hx, add_zero]).trans ?_
  rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  refine (measure_mono (subset_univ B)).trans ?_
  have h1 := congrArg (fun μ : Measure ℂ => μ univ) (rd_area_dil hη c1 H (-T))
  simp only [neg_add_cancel_right] at h1
  have hm : Measurable fun x : ℂ => ((Real.exp (- -T) : ℝ) : ℂ) * x := by fun_prop
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at h1
  rw [← h1]
  exact rd_area_le hη (by fun_prop) hh (H.dil hη _) MeasurableSet.univ fun x _ => by linarith

/-- The path on the two sides. -/
def cpI (a : ℝ) (w : MoT.HalfPath) : C(ℝ, ℝ) := ⟨fun s => √2 * w (-s).toNNReal - a * (-s).toNNReal, by fun_prop⟩
def cpO (a : ℝ) (w : MoT.HalfPath) : C(ℝ, ℝ) := ⟨fun s => √2 * w s.toNNReal - a * s.toNNReal, by fun_prop⟩

theorem measurable_cpI : Measurable (cpI a) := ContinuousMap.measurable_iff_eval.2 fun x =>
  ((ContinuousMap.measurable_eval (-x).toNNReal).const_mul _).sub_const _
theorem measurable_cpO : Measurable (cpO a) := ContinuousMap.measurable_iff_eval.2 fun x =>
  ((ContinuousMap.measurable_eval x.toNNReal).const_mul _).sub_const _

theorem unl (p : MoT.HalfPath) (τ : ℝ≥0) : √2 * unlin a p τ - a * τ = p τ := by
  show √2 * ((√2)⁻¹ * (p τ + a * τ)) - a * τ = p τ
  rw [mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos)]; ring

theorem pathI {p : MoT.HalfPath} {M : ℝ} {b : TwoSided} (H : GoodMax a p M b) {s : ℝ} (hs : s ≤ 0) :
    cpI a (unlin a p) s = M + hat 2 a b (s + argF p) := by
  show √2 * unlin a p _ - a * _ = _
  rw [unl, H.path, H.arg, Real.coe_toNNReal _ (by linarith)]
  congr 2; ring

theorem pathO {p : MoT.HalfPath} {M : ℝ} {b : TwoSided} (H : GoodMax a p M b) (hb : GoodTwo b) {s : ℝ} (hs : 0 ≤ s) :
    cpO a (unlin a p) s = M + hat 2 a (swap b) (s + -argF p) := by
  show √2 * unlin a p _ - a * _ = _
  rw [unl, H.path, H.arg, Real.coe_toNNReal _ hs, S04C1.hat_swap zero_le_two a hb]
  congr 2; ring

theorem cont_swap {b : TwoSided} (hb : GoodTwo b) (h : Continuous (hat 2 a b)) : Continuous (hat 2 a (swap b)) := by
  rw [show hat 2 a (swap b) = fun x => hat 2 a b (-x) from funext fun x => S04C1.hat_swap zero_le_two a hb x]
  fun_prop

theorem ae_goodTwo : ∀ᵐ b ∂twoSided, GoodTwo b := by
  have h : ∀ᵐ ω ∂twoSided.prod (gaussField hWin latH), GoodTwo ω.1 := SRO3.ae_good_sample latH
  exact (Measure.ae_ae_of_ae_prod h).mono fun b hb => hb.exists.elim fun _ h => h

def inR : Set ℝ := {x | |x| ≤ 1}
def exR : Set ℝ := {x | 1 ≤ |x|}
def inC : Set ℂ := {z | ‖z‖ ≤ 1}
def exC : Set ℂ := {z | 1 ≤ ‖z‖}
theorem meas_inR : MeasurableSet inR := measurableSet_le (by fun_prop) measurable_const
theorem meas_exR : MeasurableSet exR := measurableSet_le measurable_const (by fun_prop)
theorem meas_inC : MeasurableSet inC := measurableSet_le (by fun_prop) measurable_const
theorem meas_exC : MeasurableSet exC := measurableSet_le measurable_const (by fun_prop)

/-- **Moments on the two sides.** -/
theorem side_mom (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) {q : ℝ} (hq : 0 < q) (hqa : q * η ≤ a / 2) :
    (∫⁻ r : MoT.HalfPath × HField, ln η (rd η (cpI a r.1) r.2) inR ^ q ∂MoT.wiener.prod (gaussField hWin latH) ≤
        2 * ∫⁻ ω, ln η (hl a η ω) univ ^ q ∂twoSided.prod (gaussField hWin latH)) ∧
    (∫⁻ r : MoT.HalfPath × HField, ln η (rd η (cpO a r.1) r.2) exR ^ q ∂MoT.wiener.prod (gaussField hWin latH) ≤
        2 * ∫⁻ ω, ln η (hl a η ω) univ ^ q ∂twoSided.prod (gaussField hWin latH)) ∧
    (∫⁻ r : MoT.HalfPath × HField, ar η (rd η (cpI a r.1) r.2) inC ^ q ∂MoT.wiener.prod (gaussField hWin latH) ≤
        2 * ∫⁻ ω, ar η (hl a η ω) univ ^ q ∂twoSided.prod (gaussField hWin latH)) ∧
    (∫⁻ r : MoT.HalfPath × HField, ar η (rd η (cpO a r.1) r.2) exC ^ q ∂MoT.wiener.prod (gaussField hWin latH) ≤
        2 * ∫⁻ ω, ar η (hl a η ω) univ ^ q ∂twoSided.prod (gaussField hWin latH)) := by
  obtain ⟨hp1, p, mp, hpl, hpg⟩ := half_gen ha
  have hae : ∀ᵐ r ∂((expLaw a).prod twoSided).prod (gaussField hWin latH), GoodMax a (p r.1) r.1.1 r.1.2 ∧ GoodTwo r.1.2 ∧ LG η r.2 := by
    have h1 : ∀ᵐ r ∂(expLaw a).prod twoSided, GoodTwo r.2 := Measure.quasiMeasurePreserving_snd.ae ae_goodTwo
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hpg.and h1), Measure.quasiMeasurePreserving_snd.ae (ae_LG hη)] with r h2 h3
    exact ⟨h2.1, h2.2, h3⟩
  have hlam : q * (η / 2) ≤ a / 2 := by nlinarith [hη.1]
  have mfI : Measurable fun r : MoT.HalfPath × HField => rd η (cpI a r.1) r.2 := measurable_rd (measurable_cpI.comp measurable_fst) measurable_snd
  have mfO : Measurable fun r : MoT.HalfPath × HField => rd η (cpO a r.1) r.2 := measurable_rd (measurable_cpO.comp measurable_fst) measurable_snd
  have mh : Measurable (hl a η) := P283.measurable_hl a η
  have msw : MeasurePreserving (fun ω : TwoSided × HField => (swap ω.1, ω.2)) (twoSided.prod (gaussField hWin latH))
      (twoSided.prod (gaussField hWin latH)) := S04C1.swap_law.prod (MeasurePreserving.id _)
  have l0 : ∀ {x : ℝ}, x ∈ inR → Real.log |x| ≤ 0 := fun h => Real.log_nonpos (abs_nonneg _) h
  have l1 : ∀ {x : ℝ}, x ∈ exR → 0 ≤ Real.log |x| := fun h => Real.log_nonneg h
  have l0' : ∀ {x : ℂ}, x ∈ inC → Real.log ‖x‖ ≤ 0 := fun h => Real.log_nonpos (norm_nonneg _) h
  have l1' : ∀ {x : ℂ}, x ∈ exC → 0 ≤ Real.log ‖x‖ := fun h => Real.log_nonneg h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine half_mom (σ := -1) (lam := η / 2) ha hq hlam mp hpl hp1 ((measurable_ln meas_inR).comp mfI) (S := fun ω => ln η (hl a η ω) univ)
      ((measurable_ln MeasurableSet.univ).comp mh) (hae.mono fun r hr => ?_)
    have h := gen_len hη (cpI a (unlin a (p r.1))).continuous hr.1.cont hr.2.2 (M := r.1.1) (T := argF (p r.1)) meas_inR
      fun x hx => pathI hr.1 (l0 hx)
    rw [neg_one_mul]; exact h
  · have h2 := half_mom (σ := 1) (lam := η / 2) ha hq hlam mp hpl hp1 ((measurable_ln meas_exR).comp mfO)
      (S := fun ω => ln η (hl a η (swap ω.1, ω.2)) univ)
      ((measurable_ln MeasurableSet.univ).comp (mh.comp msw.measurable)) (hae.mono fun r hr => by
        have h := gen_len hη (cpO a (unlin a (p r.1))).continuous (cont_swap hr.2.1 hr.1.cont) hr.2.2 (M := r.1.1) (T := -argF (p r.1)) meas_exR
          fun x hx => pathO hr.1 hr.2.1 (l1 hx)
        rw [one_mul]; rw [neg_neg] at h; exact h)
    refine h2.trans (le_of_eq (congrArg _ ?_))
    exact msw.lintegral_comp (((measurable_ln MeasurableSet.univ).comp mh).pow_const q)
  · refine half_mom (σ := -1) (lam := η) ha hq hqa mp hpl hp1 ((measurable_ar meas_inC).comp mfI) (S := fun ω => ar η (hl a η ω) univ)
      ((measurable_ar MeasurableSet.univ).comp mh) (hae.mono fun r hr => ?_)
    have h := gen_area hη (cpI a (unlin a (p r.1))).continuous hr.1.cont hr.2.2 (M := r.1.1) (T := argF (p r.1)) meas_inC
      fun x hx => pathI hr.1 (l0' hx)
    rw [neg_one_mul]; exact h
  · have h2 := half_mom (σ := 1) (lam := η) ha hq hqa mp hpl hp1 ((measurable_ar meas_exC).comp mfO)
      (S := fun ω => ar η (hl a η (swap ω.1, ω.2)) univ)
      ((measurable_ar MeasurableSet.univ).comp (mh.comp msw.measurable)) (hae.mono fun r hr => by
        have h := gen_area hη (cpO a (unlin a (p r.1))).continuous (cont_swap hr.2.1 hr.1.cont) hr.2.2 (M := r.1.1) (T := -argF (p r.1)) meas_exC
          fun x hx => pathO hr.1 hr.2.1 (l1' hx)
        rw [one_mul]; rw [neg_neg] at h; exact h)
    refine h2.trans (le_of_eq (congrArg _ ?_))
    exact msw.lintegral_comp (((measurable_ar MeasurableSet.univ).comp mh).pow_const q)

end CriticalFK.P433
