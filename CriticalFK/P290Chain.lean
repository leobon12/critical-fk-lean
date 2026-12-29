import CriticalFK.P287Mass

/-! P290, 4: the chain up to a uniform local time. `∫ e^{-Σp}(1 - e^{-Σφ}) ≤ ν(1-e^{-φ}) / ν(1-e^{-p})²`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41 CriticalFK.P287

theorem measurable_nexp : Measurable POIA.nexp := POIA.continuous_nexp.measurable

theorem tot_add {X : Type} (p q : X → ℝ≥0∞) (r : RawChain X) : tot (fun x => p x + q x) r = tot p r + tot q r := by
  have := tot_const 1 p q r
  simp only [one_mul] at this
  exact this.symm

/-- `1 - e^{-(a+b)} ≤ (1-e^{-a}) + (1-e^{-b})`. -/
theorem one_sub_add (a b : ℝ≥0∞) : 1 - POIA.nexp (a + b) ≤ (1 - POIA.nexp a) + (1 - POIA.nexp b) := by
  have ha : POIA.nexp a ≤ 1 := POIA.nexp_le_one a
  have hb : POIA.nexp b ≤ 1 := POIA.nexp_le_one b
  rw [POIA.nexp_add, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = (1 - POIA.nexp a) + POIA.nexp a * 1 := by rw [mul_one, tsub_add_cancel_of_le ha]
    _ ≤ (1 - POIA.nexp a) + POIA.nexp a * ((1 - POIA.nexp b) + POIA.nexp b) := by rw [tsub_add_cancel_of_le hb]
    _ ≤ (1 - POIA.nexp a) + ((1 - POIA.nexp b) + POIA.nexp a * POIA.nexp b) := by
        rw [mul_add]; gcongr; exact mul_le_of_le_one_left zero_le ha
    _ = _ := by ring

theorem one_sub_mul (a b : ℝ≥0∞) : 1 - POIA.nexp (a * b) ≤ a * b := by
  rcases eq_or_ne (a * b) ⊤ with h | h
  · rw [h]; exact le_top
  · rw [← ENNReal.ofReal_toReal h, POIA.nexp_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(a * b).toReal)])

variable {ν : Measure HField} [SigmaFinite ν]

/-- One level. -/
theorem level_bound {p φ : HField → ℝ≥0∞} (hp : Measurable p) (hφ : Measurable φ) (u : ℝ) :
    ∫⁻ r, POIA.nexp (tot p (upTo u r)) * (1 - POIA.nexp (tot φ (upTo u r))) ∂PC ν ≤
      POIA.nexp (ENNReal.ofReal u * ∫⁻ y, (1 - POIA.nexp (p y)) ∂ν) * (ENNReal.ofReal u * ∫⁻ y, (1 - POIA.nexp (φ y)) ∂ν) := by
  set A := ∫⁻ y, (1 - POIA.nexp (p y)) ∂ν
  set B := ∫⁻ y, (1 - POIA.nexp (φ y)) ∂ν
  have mu : Measurable fun r : RawChain HField => upTo u r := measurable_upTo.comp (measurable_const.prodMk measurable_id)
  have m2 : Measurable fun r : RawChain HField => POIA.nexp (tot (fun x => p x + φ x) (upTo u r)) :=
    measurable_nexp.comp ((measurable_tot (hp.add hφ)).comp mu)
  have e : ∀ r : RawChain HField, POIA.nexp (tot p (upTo u r)) * (1 - POIA.nexp (tot φ (upTo u r))) =
      POIA.nexp (tot p (upTo u r)) - POIA.nexp (tot (fun x => p x + φ x) (upTo u r)) := fun r => by
    rw [tot_add, POIA.nexp_add, ENNReal.mul_sub fun _ _ => (POIA.nexp_le_one _).trans_lt ENNReal.one_lt_top |>.ne, mul_one]
  simp_rw [e]
  have hle : ∀ r : RawChain HField, POIA.nexp (tot (fun x => p x + φ x) (upTo u r)) ≤ POIA.nexp (tot p (upTo u r)) := fun r => by
    rw [tot_add, POIA.nexp_add]; exact mul_le_of_le_one_right zero_le (POIA.nexp_le_one _)
  have hs := lap_tot (ν := ν) (p := fun x => p x + φ x) (hp.add hφ) u
  have hfin : ∫⁻ r, POIA.nexp (tot (fun x => p x + φ x) (upTo u r)) ∂PC ν ≠ ⊤ := by
    rw [hs]; exact ((POIA.nexp_le_one _).trans_lt ENNReal.one_lt_top).ne
  rw [lintegral_sub m2 hfin (Eventually.of_forall hle), lap_tot hp, hs]
  have h1 : ∫⁻ y, (1 - POIA.nexp (p y + φ y)) ∂ν ≤ A + B := by
    refine (lintegral_mono fun y => one_sub_add _ _).trans (le_of_eq ?_)
    exact lintegral_add_left (measurable_const.sub (measurable_nexp.comp hp)) _
  have h2 : POIA.nexp (ENNReal.ofReal u * (A + B)) ≤ POIA.nexp (ENNReal.ofReal u * ∫⁻ y, (1 - POIA.nexp (p y + φ y)) ∂ν) :=
    POIA.nexp_antitone (by gcongr)
  calc _ ≤ POIA.nexp (ENNReal.ofReal u * A) - POIA.nexp (ENNReal.ofReal u * (A + B)) := tsub_le_tsub_left h2 _
    _ = POIA.nexp (ENNReal.ofReal u * A) * (1 - POIA.nexp (ENNReal.ofReal u * B)) := by
        rw [mul_add, POIA.nexp_add, ENNReal.mul_sub fun _ _ => ((POIA.nexp_le_one _).trans_lt ENNReal.one_lt_top).ne, mul_one]
    _ ≤ _ := by gcongr; exact one_sub_mul _ _

/-- **The bound for the chain** of intensity `ν`, integrated over the level. -/
theorem chain_bound {p φ : HField → ℝ≥0∞} (hp : Measurable p) (hφ : Measurable φ) {Φ : ℝ} (hΦ : 0 < Φ)
    (h : ∫⁻ y, (1 - POIA.nexp (p y)) ∂ν = ENNReal.ofReal Φ) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r, POIA.nexp (tot p (upTo u r)) * (1 - POIA.nexp (tot φ (upTo u r))) ∂PC ν ≤
      ENNReal.ofReal ((Φ ^ 2)⁻¹) * ∫⁻ y, (1 - POIA.nexp (φ y)) ∂ν := by
  refine (setLIntegral_mono' (g := fun u => ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-(Φ * u))) * ∫⁻ y, (1 - POIA.nexp (φ y)) ∂ν)
    measurableSet_Ioi fun u hu => (level_bound hp hφ u).trans (le_of_eq ?_)).trans (le_of_eq ?_)
  · have hu' : (0 : ℝ) < u := hu
    rw [h, ← ENNReal.ofReal_mul hu'.le, POIA.nexp_ofReal (by positivity), mul_comm u]; ring
  · rw [← lint_u hΦ]
    exact lintegral_mul_const _ (ENNReal.measurable_ofReal.mul (by fun_prop))

/-- The same for `chainUpTo`. -/
theorem chainUpTo_bound {γ : ℝ} [SigmaFinite (beadLaw γ (beadWeight γ))] {p φ : HField → ℝ≥0∞} (hp : Measurable p) (hφ : Measurable φ)
    {Φ : ℝ} (hΦ : 0 < Φ) (h : ∫⁻ y, (1 - POIA.nexp (p y)) ∂beadLaw γ (beadWeight γ) = ENNReal.ofReal Φ) :
    ∫⁻ r, POIA.nexp (tot p r) * (1 - POIA.nexp (tot φ r)) ∂chainUpTo γ (chainWeight γ) ≤
      ENNReal.ofReal ((Φ ^ 2)⁻¹) * ∫⁻ y, (1 - POIA.nexp (φ y)) ∂beadLaw γ (beadWeight γ) := by
  have e : chainLaw γ (chainWeight γ) = PC (beadLaw γ (beadWeight γ)) := by
    have : γ ^ 2 - chainWeight γ = beadWeight γ := by unfold chainWeight beadWeight; ring
    unfold chainLaw PC; simp only [this]
  have m : Measurable fun r : RawChain HField => POIA.nexp (tot p r) * (1 - POIA.nexp (tot φ r)) :=
    (measurable_nexp.comp (measurable_tot hp)).mul (measurable_const.sub (measurable_nexp.comp (measurable_tot hφ)))
  rw [chainUpTo, lintegral_map m measurable_upTo, lintegral_prod (fun q : ℝ × RawChain HField => POIA.nexp (tot p (upTo q.1 q.2)) * (1 - POIA.nexp (tot φ (upTo q.1 q.2))))
    (m.comp measurable_upTo).aemeasurable, e]
  exact chain_bound hp hφ hΦ h

end CriticalFK.P290
