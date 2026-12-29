import CriticalFK.P604Base
import CriticalFK.P603Slab

/-! P604, moments pass from the pinned half-plane field to the free field of the disk, for quantities which are multiplied by
`exp (κ u)` when the constant `u` is added: the exchange of the constants gives an identity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P604
open MoT MoT.S03F1 MoT.S03A5 MoT.Sk03 CriticalFK.S49 CriticalFK.P603

/-- The window `[1, e)` of values. -/
def wdw : ℝ≥0∞ → ℝ≥0∞ := (Ico 1 (ex 1)).indicator 1

theorem measurable_wdw : Measurable wdw := measurable_one.indicator measurableSet_Ico

def wconst (κ q : ℝ) : ℝ≥0∞ := ∫⁻ u : ℝ, ex (-(κ * q) * u) * wdw (ex (κ * u))

theorem wdw_ex (t : ℝ) : wdw (ex t) = (Ico (0 : ℝ) 1).indicator 1 t := by
  have h1 : ex t ∈ Ico 1 (ex 1) ↔ t ∈ Ico (0 : ℝ) 1 := by
    rw [← ex_zero]
    unfold ex
    rw [mem_Ico, mem_Ico, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _),
      Real.exp_le_exp, Real.exp_lt_exp]
  unfold wdw
  by_cases h : t ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (h1.2 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h1.1 h')]

theorem wconst_pos {κ q : ℝ} (hκ : 0 < κ) : wconst κ q ≠ 0 := by
  have hm : Measurable fun u : ℝ => ex (-(κ * q) * u) * wdw (ex (κ * u)) :=
    ((measurable_ex.comp (measurable_const_mul _))).mul (measurable_wdw.comp (measurable_ex.comp (measurable_const_mul _)))
  intro h
  have h1 := (lintegral_eq_zero_iff hm).1 h
  have h2 : volume (Ioo (0 : ℝ) (1 / κ)) = 0 := by
    refine measure_mono_null (fun u hu => ?_) h1
    intro h3
    have h3 : ex (-(κ * q) * u) * wdw (ex (κ * u)) = 0 := h3
    have h4 : κ * u ∈ Ico (0 : ℝ) 1 := ⟨(mul_pos hκ hu.1).le, by have := (lt_div_iff₀ hκ).1 hu.2; linarith⟩
    rw [wdw_ex, indicator_of_mem h4, Pi.one_apply, mul_one] at h3
    exact ex_ne_zero _ h3
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  have : 0 < 1 / κ := by positivity
  linarith

theorem wconst_top {κ q : ℝ} (hκ : 0 < κ) (hq : 0 ≤ q) : wconst κ q ≠ ⊤ := by
  have h : wconst κ q ≤ ∫⁻ u in Icc (0 : ℝ) (1 / κ), 1 := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun u => ?_
    rw [wdw_ex]
    by_cases hu : κ * u ∈ Ico (0 : ℝ) 1
    · have h0 : 0 ≤ u := nonneg_of_mul_nonneg_right hu.1 hκ
      have h1 : u ∈ Icc (0 : ℝ) (1 / κ) := ⟨h0, (le_div_iff₀ hκ).2 (by linarith [hu.2])⟩
      rw [indicator_of_mem hu, indicator_of_mem h1, Pi.one_apply, mul_one, ← ex_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg hκ.le hq) h0]))
    · rw [indicator_of_notMem hu, mul_zero]; exact bot_le
  refine (h.trans_lt ?_).ne
  rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem wdw_int {κ q : ℝ} (hκ : 0 < κ) (hq : 0 < q) (z : ℝ≥0∞) :
    ∫⁻ u : ℝ, ex (-(κ * q) * u) * wdw (ex (κ * u) * z) = if z = ⊤ then 0 else z ^ q * wconst κ q := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [ite_eq_right ENNReal.zero_ne_top, ENNReal.zero_rpow_of_pos hq, zero_mul]
    have : wdw 0 = 0 := indicator_of_notMem (fun h => absurd h.1 (by simp)) _
    simp [this]
  rcases eq_or_ne z ⊤ with rfl | ht
  · rw [ite_eq_left rfl]
    have : ∀ u : ℝ, wdw (ex (κ * u) * ⊤) = 0 := fun u => by
      rw [ENNReal.mul_top (ex_ne_zero _)]
      exact indicator_of_notMem (fun h => absurd h.2 (by simp)) _
    simp [this]
  · rw [ite_eq_right ht]
    set c := Real.log z.toReal / κ with hc
    have hz : z = ex (κ * c) := by
      have : 0 < z.toReal := ENNReal.toReal_pos h0 ht
      rw [hc, mul_div_cancel₀ _ hκ.ne']
      unfold ex; rw [Real.exp_log this, ENNReal.ofReal_toReal ht]
    have h1 : ∀ u, ex (κ * u) * z = ex (κ * (u + c)) := fun u => by rw [hz, ← ex_add]; congr 1; ring
    simp only [h1]
    have h2 := lint_sub (-(κ * q)) c fun t => wdw (ex (κ * t))
    rw [h2, wconst, hz, ex_rpow]
    congr 2; ring

variable {κ q : ℝ} {Z : PField → ℝ≥0∞}

/-- **Transfer of a moment.** -/
theorem transfer (hκ : 0 < κ) (hq : 0 < q) (hZ : Measurable Z)
    (ha : ∀ᵐ Y ∂S24N8A.fr, ∀ u, Z (shift (comp pWin fi Y) u) = ex (κ * u) * Z (comp pWin fi Y))
    (hb : ∀ᵐ h ∂freeP, ∀ u, Z (shift (h + regular pWin fun z => κ * q * pw Complex.I z) u) =
      ex (κ * u) * Z (h + regular pWin fun z => κ * q * pw Complex.I z))
    (hf : ∀ᵐ h ∂freeP, Z (h + regular pWin fun z => κ * q * pw Complex.I z) ≠ ⊤) :
    ∫⁻ h, Z (h + regular pWin fun z => κ * q * pw Complex.I z) ^ q ∂freeP ≤ ∫⁻ Y, Z (comp pWin fi Y) ^ q ∂S24N8A.fr := by
  have e := exchange Iim (-(κ * q)) (Ψ := fun h => wdw (Z h)) (measurable_wdw.comp hZ)
  have hw0 := wconst_pos (q := q) hκ
  have hwt := wconst_top hκ hq.le
  have mex : Measurable fun u : ℝ => ex (-(κ * q) * u) := measurable_ex.comp (measurable_const_mul _)
  have hP : IsProbabilityMeasure S24N8A.fr := gauss_fr.1
  have mc : Measurable (comp pWin fi : HField → PField) := measurable_comp (conf_rootH Iim)
  have ms : ∀ {F : Type} [MeasurableSpace F] {k : F → PField}, Measurable k → Measurable fun p : ℝ × F => ex (-(κ * q) * p.1) * wdw (Z (shift (k p.2) p.1)) :=
    fun hk => (mex.comp measurable_fst).mul (measurable_wdw.comp (hZ.comp (measurable_shift2.comp ((hk.comp measurable_snd).prodMk measurable_fst))))
  have ma : Measurable fun h : PField => h + regular pWin fun z => κ * q * pw Complex.I z :=
    S03S2.meas_add measurable_id measurable_const
  have l : ∀ {F : Type} [MeasurableSpace F] {μ : Measure F} [SFinite μ] {k : F → PField}, Measurable k →
      (∀ᵐ x ∂μ, ∀ u, Z (shift (k x) u) = ex (κ * u) * Z (k x)) →
      ∫⁻ u : ℝ, ex (-(κ * q) * u) * ∫⁻ x, wdw (Z (shift (k x) u)) ∂μ = ∫⁻ x, (if Z (k x) = ⊤ then 0 else Z (k x) ^ q * wconst κ q) ∂μ := by
    intro F _ μ _ k hk h
    have e1 : ∀ u : ℝ, ex (-(κ * q) * u) * ∫⁻ x, wdw (Z (shift (k x) u)) ∂μ = ∫⁻ x, ex (-(κ * q) * u) * wdw (Z (shift (k x) u)) ∂μ := fun u =>
      (lintegral_const_mul' _ _ (ex_ne_top _)).symm
    simp only [e1]
    rw [lintegral_lintegral_swap (ms hk).aemeasurable]
    refine lintegral_congr_ae (h.mono fun x hx => ?_)
    simp only [hx]
    exact wdw_int hκ hq _
  have e2 := l (μ := S24N8A.fr) mc ha
  have e3 := l (μ := freeP) ma hb
  have e4 : (fun z => -(-(κ * q)) * pw Complex.I z) = fun z => κ * q * pw Complex.I z := by funext z; ring
  rw [e4] at e
  rw [show rootH Complex.I = fi from rfl] at e
  have e5 := e2.symm.trans (e.trans e3)
  have e6 : ∫⁻ h, (if Z (h + regular pWin fun z => κ * q * pw Complex.I z) = ⊤ then 0 else
      Z (h + regular pWin fun z => κ * q * pw Complex.I z) ^ q * wconst κ q) ∂freeP =
      (∫⁻ h, Z (h + regular pWin fun z => κ * q * pw Complex.I z) ^ q ∂freeP) * wconst κ q := by
    rw [← lintegral_mul_const' _ _ hwt]
    exact lintegral_congr_ae (hf.mono fun h hh => ite_eq_right hh)
  rw [e6] at e5
  have e7 : ∫⁻ Y, (if Z (comp pWin fi Y) = ⊤ then 0 else Z (comp pWin fi Y) ^ q * wconst κ q) ∂S24N8A.fr ≤
      (∫⁻ Y, Z (comp pWin fi Y) ^ q ∂S24N8A.fr) * wconst κ q := by
    rw [← lintegral_mul_const' _ _ hwt]
    refine lintegral_mono fun Y => ?_
    simp only
    split_ifs
    · exact bot_le
    · exact le_rfl
  rw [e5] at e7
  exact (ENNReal.mul_le_mul_iff_left hw0 hwt).1 e7

end CriticalFK.P604
