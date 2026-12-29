import CriticalFK.P301Energy
import IGBlueprint.Lib.N2_2Avg

/-! Step 2 of `FreeStrands`: Cauchy-Schwarz on the lines of the strip. A function which vanishes somewhere on every vertical
line has its square controlled by its energy, and connected sets on which it is `1` are small. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric IGBlueprint
open scoped ENNReal

namespace CriticalFK.P301

/-- The density of the energy. -/
def dens (g : ℂ → ℝ) (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2)

theorem measurable_dens (g : ℂ → ℝ) : Measurable (dens g) :=
  ((measurable_fderiv ℝ g).norm.pow_const 2).ennreal_ofReal

theorem isOpen_strip : IsOpen Sopen :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem line_sq {S : Set ℂ} (hS : IsOpen S) {g : ℂ → ℝ} (hg : ContDiffOn ℝ 1 g S) {γ : ℝ → ℂ} {v : ℂ}
    (hγ : ∀ t, HasDerivAt γ v t) (hv : ‖v‖ ≤ 1) {a b : ℝ} (hab : a ≤ b)
    (hin : ∀ t ∈ Icc a b, γ t ∈ S) :
    ENNReal.ofReal ((g (γ b) - g (γ a)) ^ 2) ≤
      ENNReal.ofReal (b - a) * ∫⁻ t in Icc a b, dens g (γ t) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t => g (γ t)) (fderiv ℝ g (γ t) v) t := by
    intro t ht
    have h1 : DifferentiableAt ℝ g (γ t) :=
      (hg.contDiffAt (hS.mem_nhds (hin t ht))).differentiableAt one_ne_zero
    exact h1.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hfc : ContinuousOn (fun t => fderiv ℝ g (γ t)) (Icc a b) :=
    (hg.continuousOn_fderiv_of_isOpen hS le_rfl).comp hγc.continuousOn hin
  have hdc : ContinuousOn (fun t => fderiv ℝ g (γ t) v) (Icc a b) := hfc.clm_apply continuousOn_const
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hi1 : IntervalIntegrable (fun t => fderiv ℝ g (γ t) v) volume a b :=
    (hu ▸ hdc : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => (fderiv ℝ g (γ t) v) ^ 2) volume a b :=
    (hu ▸ hdc.pow 2 : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hi3 : IntegrableOn (fun t => ‖fderiv ℝ g (γ t)‖ ^ 2) (Icc a b) :=
    (hfc.norm.pow 2).integrableOn_compact isCompact_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hu ▸ ht)) hi1
  have hcs := Lib.N2_2Avg.sq_intervalIntegral_le hab hi1 hi2
  rw [hftc] at hcs
  have hle : ∫ t in a..b, (fderiv ℝ g (γ t) v) ^ 2 ≤ ∫ t in Icc a b, ‖fderiv ℝ g (γ t)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_mono_on ((hdc.pow 2).integrableOn_compact isCompact_Icc) hi3
      measurableSet_Icc fun t _ => ?_
    have h1 := (fderiv ℝ g (γ t)).le_opNorm v
    have h2 : ‖fderiv ℝ g (γ t) v‖ ≤ ‖fderiv ℝ g (γ t)‖ :=
      h1.trans (mul_le_of_le_one_right (norm_nonneg _) hv)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hen : ∫⁻ t in Icc a b, dens g (γ t) =
      ENNReal.ofReal (∫ t in Icc a b, ‖fderiv ℝ g (γ t)‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hi3 (.of_forall fun _ => sq_nonneg _)).symm
  rw [hen, ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
  exact ENNReal.ofReal_le_ofReal
    (hcs.trans (mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hab)))

/-- The same without order of the ends. -/
theorem line_sq' {S : Set ℂ} (hS : IsOpen S) {g : ℂ → ℝ} (hg : ContDiffOn ℝ 1 g S) {γ : ℝ → ℂ} {v : ℂ}
    (hγ : ∀ t, HasDerivAt γ v t) (hv : ‖v‖ ≤ 1) {I : Set ℝ} (hI : OrdConnected I)
    (hin : ∀ t ∈ I, γ t ∈ S) {a b l : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hl : |a - b| ≤ l) :
    ENNReal.ofReal ((g (γ a) - g (γ b)) ^ 2) ≤
      ENNReal.ofReal l * ∫⁻ t in I, dens g (γ t) := by
  rcases le_total a b with h | h
  · have hs : Icc a b ⊆ I := hI.out ha hb
    have h1 := line_sq hS hg hγ hv h fun t ht => hin t (hs ht)
    rw [show (g (γ a) - g (γ b)) ^ 2 = (g (γ b) - g (γ a)) ^ 2 by ring]
    refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (lintegral_mono_set hs))
    rw [abs_sub_comm] at hl
    exact (le_abs_self _).trans hl
  · have hs : Icc b a ⊆ I := hI.out hb ha
    have h1 := line_sq hS hg hγ hv h fun t ht => hin t (hs ht)
    exact h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hl))
      (lintegral_mono_set hs))

theorem deriv_vert (x t : ℝ) : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I t := by
  have h : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I x t
  rw [h]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (x : ℂ)

theorem deriv_hor (y t : ℝ) : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 t := by
  have h : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I t y
  rw [h]
  simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I)

/-- Fubini on the strip, vertical lines inside. -/
theorem fubini_vert {φ : ℂ → ℝ≥0∞} (hφ : Measurable (Sopen.indicator φ)) :
    ∫⁻ w in Sopen, φ w = ∫⁻ x : ℝ, ∫⁻ y in Ioo 0 Real.pi, φ ⟨x, y⟩ := by
  rw [← lintegral_indicator isOpen_strip.measurableSet,
    ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod (fun a => Sopen.indicator φ (Complex.measurableEquivRealProd.symm a))
      (hφ.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  rfl

/-- Fubini on the strip, horizontal lines inside. -/
theorem fubini_hor {φ : ℂ → ℝ≥0∞} (hφ : Measurable (Sopen.indicator φ)) :
    ∫⁻ w in Sopen, φ w = ∫⁻ y in Ioo 0 Real.pi, ∫⁻ x : ℝ, φ ⟨x, y⟩ := by
  rw [← lintegral_indicator isOpen_strip.measurableSet,
    ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod,
    lintegral_prod_symm (fun a => Sopen.indicator φ (Complex.measurableEquivRealProd.symm a))
      (hφ.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ Ioo 0 Real.pi
  · rw [indicator_of_mem hy]
    refine lintegral_congr fun x => ?_
    exact indicator_of_mem (show (⟨x, y⟩ : ℂ) ∈ Sopen from hy) φ
  · rw [indicator_of_notMem hy]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact indicator_of_notMem (show (⟨x, y⟩ : ℂ) ∉ Sopen from hy) φ

variable {g : ℂ → ℝ}

/-- `g` vanishes somewhere on every vertical line. -/
def Vanish (g : ℂ → ℝ) : Prop := ∀ x : ℝ, ∃ y ∈ Ioo 0 Real.pi, g ⟨x, y⟩ = 0

theorem vert_sq (hg : ContDiffOn ℝ 1 g Sopen) (hz : Vanish g) (x : ℝ) {y : ℝ}
    (hy : y ∈ Ioo 0 Real.pi) :
    ENNReal.ofReal (g ⟨x, y⟩ ^ 2) ≤
      ENNReal.ofReal Real.pi * ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ := by
  obtain ⟨y₀, hy₀, h0⟩ := hz x
  have h := line_sq' isOpen_strip hg (deriv_vert x) (by simp) ordConnected_Ioo
    (fun t ht => ht) hy hy₀ (l := Real.pi)
    (abs_le.2 ⟨by linarith [hy.1, hy₀.2], by linarith [hy.2, hy₀.1]⟩)
  simpa only [h0, sub_zero] using h

/-- **Poincaré.** -/
theorem poincare (hg : ContDiffOn ℝ 1 g Sopen) (hz : Vanish g) :
    ∫⁻ w in Sopen, ENNReal.ofReal (g w ^ 2) ≤
      ENNReal.ofReal (Real.pi ^ 2) * ∫⁻ w in Sopen, dens g w := by
  classical
  have hm : Measurable (Sopen.indicator fun w => ENNReal.ofReal (g w ^ 2)) := by
    have h1 : ContinuousOn (fun w => ENNReal.ofReal (g w ^ 2)) Sopen :=
      ENNReal.continuous_ofReal.comp_continuousOn (hg.continuousOn.pow 2)
    have := h1.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const
      isOpen_strip.measurableSet
    exact (piecewise_eq_indicator (s := Sopen) (f := fun w => ENNReal.ofReal (g w ^ 2))) ▸ this
  rw [fubini_vert hm, fubini_vert ((measurable_dens g).indicator isOpen_strip.measurableSet),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  calc ∫⁻ y in Ioo 0 Real.pi, ENNReal.ofReal (g ⟨x, y⟩ ^ 2)
      ≤ ∫⁻ _ in Ioo 0 Real.pi, ENNReal.ofReal Real.pi * ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ :=
        setLIntegral_mono measurable_const fun y hy => vert_sq hg hz x hy
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, sq, ENNReal.ofReal_mul Real.pi_pos.le]
        ring

/-- **Connected sets on which `g = 1` are small** if the energy is small. -/
theorem small_width (hg : ContDiffOn ℝ 1 g Sopen) (hz : Vanish g)
    (hE : ∫⁻ w in Sopen, dens g w ≤ ENNReal.ofReal (1 / 100)) {C : Set ℂ} (hC : IsPreconnected C)
    (hCS : C ⊆ Sopen) (hC1 : ∀ w ∈ C, g w = 1) {p q : ℂ} (hp : p ∈ C) (hq : q ∈ C) :
    q.re - p.re < 1 := by
  have hpi := Real.pi_pos
  have hline : ∀ x ∈ Icc p.re q.re,
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal Real.pi * ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ := by
    intro x hx
    obtain ⟨w, hw, hwx⟩ := hC.intermediate_value hp hq Complex.continuous_re.continuousOn hx
    have h := vert_sq hg hz x (y := w.im) (hCS hw)
    rw [show (⟨x, w.im⟩ : ℂ) = w from Complex.ext hwx.symm rfl, hC1 w hw] at h
    simpa using h
  have h1 : ENNReal.ofReal (q.re - p.re) ≤ ENNReal.ofReal (Real.pi * (1 / 100)) := by
    calc ENNReal.ofReal (q.re - p.re) = ∫⁻ _ in Icc p.re q.re, (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, one_mul, Real.volume_Icc]
      _ ≤ ∫⁻ x in Icc p.re q.re, ENNReal.ofReal Real.pi * ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ :=
          setLIntegral_mono' measurableSet_Icc hline
      _ ≤ ∫⁻ x, ENNReal.ofReal Real.pi * ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal Real.pi * ∫⁻ w in Sopen, dens g w := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            fubini_vert ((measurable_dens g).indicator isOpen_strip.measurableSet)]
      _ ≤ _ := by rw [ENNReal.ofReal_mul hpi.le]; gcongr
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  linarith [Real.pi_lt_four]

theorem small_height (hg : ContDiffOn ℝ 1 g Sopen) (hz : Vanish g)
    (hE : ∫⁻ w in Sopen, dens g w ≤ ENNReal.ofReal (1 / 100)) {C : Set ℂ} (hC : IsPreconnected C)
    (hCS : C ⊆ Sopen) (hC1 : ∀ w ∈ C, g w = 1) {p q : ℂ} (hp : p ∈ C) (hq : q ∈ C) :
    q.im - p.im < 1 / 4 := by
  have hpi := Real.pi_pos
  have hm := (measurable_dens g).indicator isOpen_strip.measurableSet
  -- a vertical line on which `g` is small
  obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x ∈ Icc p.re (p.re + 1),
      ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ < ENNReal.ofReal (1 / (9 * Real.pi)) := by
    by_contra hcon
    push Not at hcon
    have h1 : ENNReal.ofReal (1 / (9 * Real.pi)) ≤ ENNReal.ofReal (1 / 100) :=
      calc ENNReal.ofReal (1 / (9 * Real.pi))
          = ∫⁻ _ in Icc p.re (p.re + 1), ENNReal.ofReal (1 / (9 * Real.pi)) := by
            rw [setLIntegral_const, Real.volume_Icc]; simp
        _ ≤ ∫⁻ x in Icc p.re (p.re + 1), ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ :=
            setLIntegral_mono' measurableSet_Icc hcon
        _ ≤ ∫⁻ x, ∫⁻ t in Ioo 0 Real.pi, dens g ⟨x, t⟩ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ w in Sopen, dens g w := (fubini_vert hm).symm
        _ ≤ _ := hE
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h2
    linarith [Real.pi_lt_four]
  have hsmall : ∀ y ∈ Ioo 0 Real.pi, g ⟨x₀, y⟩ ≤ 1 / 3 := by
    intro y hy
    have h1 : ENNReal.ofReal (g ⟨x₀, y⟩ ^ 2) ≤ ENNReal.ofReal (1 / 9) := by
      refine (vert_sq hg hz x₀ hy).trans ((mul_le_mul_right hx₀'.le _).trans ?_)
      rw [← ENNReal.ofReal_mul hpi.le]
      apply le_of_eq
      congr 1
      field_simp
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h1
    nlinarith
  have hline : ∀ y ∈ Icc p.im q.im,
      ENNReal.ofReal (4 / 9) ≤ ENNReal.ofReal 2 * ∫⁻ t, dens g ⟨t, y⟩ := by
    intro y hy
    obtain ⟨w, hw, hwy⟩ := hC.intermediate_value hp hq Complex.continuous_im.continuousOn hy
    have hyS : y ∈ Ioo 0 Real.pi := by rw [← hwy]; exact hCS hw
    have h := line_sq' isOpen_strip hg (deriv_hor y) (by simp) ordConnected_univ
      (fun t _ => hyS) (mem_univ w.re) (mem_univ x₀) (l := 2) (by
        have h1 := small_width hg hz hE hC hCS hC1 hp hw
        have h2 := small_width hg hz hE hC hCS hC1 hw hp
        exact abs_le.2 ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩)
    rw [show (⟨w.re, y⟩ : ℂ) = w from Complex.ext rfl hwy.symm, hC1 w hw,
      Measure.restrict_univ] at h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have := hsmall y hyS
    nlinarith
  have h1 : ENNReal.ofReal (4 / 9 * (q.im - p.im)) ≤ ENNReal.ofReal (2 * (1 / 100)) := by
    have hI : Icc p.im q.im ⊆ Ioo 0 Real.pi := fun y hy =>
      ⟨(hCS hp).1.trans_le hy.1, hy.2.trans_lt (hCS hq).2⟩
    calc ENNReal.ofReal (4 / 9 * (q.im - p.im)) = ∫⁻ _ in Icc p.im q.im, ENNReal.ofReal (4 / 9) := by
          rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ∫⁻ y in Icc p.im q.im, ENNReal.ofReal 2 * ∫⁻ t, dens g ⟨t, y⟩ :=
          setLIntegral_mono' measurableSet_Icc hline
      _ ≤ ∫⁻ y in Ioo 0 Real.pi, ENNReal.ofReal 2 * ∫⁻ t, dens g ⟨t, y⟩ := lintegral_mono_set hI
      _ = ENNReal.ofReal 2 * ∫⁻ w in Sopen, dens g w := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fubini_hor hm]
      _ ≤ _ := by rw [ENNReal.ofReal_mul (by norm_num)]; gcongr
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h1
  linarith

end CriticalFK.P301
