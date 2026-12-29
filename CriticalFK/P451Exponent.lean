import CriticalFK.P451Key

/-!
# P451, third part: `S42.Q10_exponent` without hypotheses
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P451

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

/-- (E*) in `[0,∞]` gives (E*) in `ℝ`, with integrability. -/
theorem real_of_enn {C : ℝ} {φ : ℝ → ℝ} (hC : 0 < C) (hm : Measurable φ) (hp : ∀ x, 0 ≤ x → 0 < φ x)
    {β : ℝ} (hβ : 0 < β) (k : ENNReal.ofReal (φ β) = ENNReal.ofReal (φ 0) +
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (β * (1 / ((x + β) * φ x))) ∂mu) :
    Integrable (fun x => 1 / ((x + β) * φ x)) mu ∧ φ β = φ 0 + C * β * ∫ x, 1 / ((x + β) * φ x) ∂mu := by
  have h0 : ∀ᵐ x ∂mu, 0 ≤ 1 / ((x + β) * φ x) := by
    filter_upwards [ae_mu] with x hx
    have := hp x hx.le
    positivity
  have h1 : 0 ≤ᵐ[mu] fun x => β * (1 / ((x + β) * φ x)) := by
    filter_upwards [h0] with x hx
    exact mul_nonneg hβ.le hx
  have hm1 : Measurable fun x => 1 / ((x + β) * φ x) :=
    measurable_const.div ((measurable_id.add_const β).mul hm)
  have hfin : ∫⁻ x, ENNReal.ofReal (β * (1 / ((x + β) * φ x))) ∂mu ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne', add_top] at k
    exact ENNReal.ofReal_ne_top k
  have hi' : Integrable (fun x => β * (1 / ((x + β) * φ x))) mu :=
    (lintegral_ofReal_ne_top_iff_integrable (hm1.const_mul β).aestronglyMeasurable h1).1 hfin
  have hi : Integrable (fun x => 1 / ((x + β) * φ x)) mu := by
    refine (hi'.const_mul β⁻¹).congr (.of_forall fun x => ?_)
    exact inv_mul_cancel_left₀ hβ.ne' _
  refine ⟨hi, ?_⟩
  have hI : 0 ≤ ∫ x, 1 / ((x + β) * φ x) ∂mu := integral_nonneg_of_ae h0
  have p0 := hp 0 le_rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hi' h1, integral_const_mul, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_add p0.le (by positivity),
    ENNReal.ofReal_eq_ofReal_iff (hp β hβ.le).le (by positivity)] at k
  rw [k]
  ring

theorem estar (h : S42.Masses n1 n3 c) {α : ℝ} (hα : 0 < α) : S42.EStar c (Phi n3 α) := by
  intro β hβ
  have k := key h hα.le hβ
  have e0 : up n3 0 α = ENNReal.ofReal (Phi n3 0 α) := (hasExp h le_rfl hα.le (by linarith)).2.1
  have hs : ∀ x, Phi n3 x α = Phi n3 α x := fun x => symm h x α
  simp only [hs, e0] at k
  exact real_of_enn h.pos ((Phi_meas h.meas3).comp measurable_prodMk_left)
    (fun x hx => (hasExp h hα.le hx (by linarith)).1) hβ k

theorem at_zero (h : S42.Masses n1 n3 c) {α : ℝ} (hα : 0 < α) : Phi n3 α 0 = √(Real.pi * c * α) := by
  have hc := h.pos
  have hx : ∀ x, 0 < x → Phi n3 x 0 = √x * Phi n3 1 0 := fun x hx => by
    simpa using homog h hx 1 0
  have hA : 0 < Phi n3 1 0 := (hasExp h zero_le_one le_rfl (by norm_num)).1
  have k := key h le_rfl one_pos
  have e0 : up n3 0 0 = 0 := by simp [up]
  obtain ⟨i, e⟩ := lint_pi
  have e1 : ∫⁻ x, ENNReal.ofReal (1 * (1 / ((x + 1) * Phi n3 x 0))) ∂mu =
      ENNReal.ofReal (Real.pi * (Phi n3 1 0)⁻¹) := by
    rw [← e, ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal (i.mul_const _) (by
      filter_upwards [ae_mu] with x hx0
      simp only [Pi.zero_apply]
      positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mu] with x hx0
    rw [hx x hx0]
    congr 1
    rw [one_mul, one_div, one_div, mul_inv, mul_inv, mul_inv, mul_assoc]
  rw [e0, zero_add, e1, ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_eq_ofReal_iff hA.le (by positivity)] at k
  have hsq : Phi n3 1 0 ^ 2 = Real.pi * c := by
    rw [sq]
    nth_rw 1 [k]
    field_simp
  rw [hx α hα, mul_comm (Real.pi * c), Real.sqrt_mul hα.le, ← hsq, Real.sqrt_sq hA.le]

/-- **`S42.Q10_exponent`**, no hypotheses. -/
theorem Q10_exponent_of : S42.Q10_exponent := fun _ n3 _ h =>
  ⟨Phi n3, Phi_meas h.meas3, fun _ _ ha hb hs => hasExp h ha hb hs, fun α β _ _ _ => symm h α β,
    fun _ α β ht _ _ _ => homog h ht α β, fun _ ha => estar h ha, fun _ ha => at_zero h ha⟩

end CriticalFK.P451
