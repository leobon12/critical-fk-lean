import CriticalFK.P451Exponent
import CriticalFK.P451Unique
import CriticalFK.P451Laplace

/-!
# P451: `S42.Q10_exponent` and `S42.Q10_masses`, both without hypotheses

`Q10_exponent_of` is in `P451Exponent`. For `Q10_masses`: with `k = √(c'/c)` the functions `Φ(1,·)` and `k⁻¹ Φ'(1,·)` solve the same (E*),
have the same value at 0 and the symmetry of `P451Unique`; so `Φ' = kΦ`, `n₁' = k⁻¹ n₁` (`laplace_ext`) and `n₃' = k n₃` by (C2).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P451

variable {n1 n3 n1' n3' : ℝ → ℝ → ℝ≥0∞} {c c' : ℝ}

theorem sol (h : S42.Masses n1 n3 c) : Sol c (Phi n3 1) where
  pos _ hβ := (hasExp h zero_le_one hβ (by linarith)).1
  eq := estar h one_pos
  inv β hβ := by
    have := homog h hβ β⁻¹ 1
    rw [mul_inv_cancel₀ hβ.ne', mul_one] at this
    rw [this, symm h]

/-- Change of the constant. -/
theorem Sol.scale {φ : ℝ → ℝ} {k : ℝ} (h : Sol c' φ) (hk : 0 < k) (e : c' = k ^ 2 * c) :
    Sol c fun β => k⁻¹ * φ β where
  pos β hβ := mul_pos (inv_pos.2 hk) (h.pos β hβ)
  eq β hβ := by
    have e1 : (fun x => 1 / ((x + β) * (k⁻¹ * φ x))) = fun x => k * (1 / ((x + β) * φ x)) := by
      funext x
      rw [one_div, one_div, mul_inv, mul_inv, mul_inv, inv_inv]
      ring
    obtain ⟨i, j⟩ := h.eq β hβ
    simp only [e1]
    refine ⟨i.const_mul k, ?_⟩
    rw [integral_const_mul, j, e]
    field_simp
  inv β hβ := by
    rw [h.inv β hβ]
    ring

theorem Phi_eq (h : S42.Masses n1 n3 c) (h' : S42.Masses n1' n3' c') {k : ℝ} (hk : 0 < k) (e : c' = k ^ 2 * c)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) : Phi n3' α β = k * Phi n3 α β := by
  have h0 : Phi n3 1 0 = k⁻¹ * Phi n3' 1 0 := by
    rw [at_zero h one_pos, at_zero h' one_pos, e,
      show Real.pi * (k ^ 2 * c) * 1 = k ^ 2 * (Real.pi * c * 1) by ring, Real.sqrt_mul (sq_nonneg k),
      Real.sqrt_sq hk.le, inv_mul_cancel_left₀ hk.ne']
  have h1 := uniq (sol h) ((sol h').scale hk e) h.pos h0 (β / α) (by positivity)
  have h2 := homog h hα 1 (β / α)
  have h3 := homog h' hα 1 (β / α)
  rw [mul_one, mul_div_cancel₀ _ hα.ne'] at h2 h3
  rw [h2, h3, h1]
  field_simp

theorem n1_eq (h : S42.Masses n1 n3 c) (h' : S42.Masses n1' n3' c') {k : ℝ} (hk : 0 < k) (e : c' = k ^ 2 * c) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, n1' p.1 p.2 = ENNReal.ofReal k⁻¹ * n1 p.1 p.2 := by
  refine laplace_ext (f := fun p => n1' p.1 p.2) (g := fun p => ENNReal.ofReal k⁻¹ * n1 p.1 p.2)
    h'.meas1 (h.meas1.const_mul _) ?_ ?_
  · have := (hasExp h' zero_le_one zero_le_one (by norm_num)).2.2
    exact this.trans_ne ENNReal.ofReal_ne_top
  · intro α β hα hβ
    have e1 := (hasExp h hα.le hβ.le (by linarith)).2.2
    have e2 := (hasExp h' hα.le hβ.le (by linarith)).2.2
    refine e2.trans ?_
    rw [Phi_eq h h' hk e hα hβ.le, mul_inv, ENNReal.ofReal_mul (inv_pos.2 hk).le, ← e1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun a => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun b => mul_left_comm _ _ _

theorem n3_eq (h : S42.Masses n1 n3 c) (h' : S42.Masses n1' n3' c') {k : ℝ} (hk : 0 < k) (e : c' = k ^ 2 * c) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, n3' p.1 p.2 = ENNReal.ofReal k * n3 p.1 p.2 := by
  have h1 := n1_eq h h' hk e
  rw [← mu_prod] at h1
  have h2 : ∀ᵐ q ∂(mu.prod mu), n1' q.2 q.1 = ENNReal.ofReal k⁻¹ * n1 q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := mu) (ν := mu)).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ p ∂(mu.prod mu), ∀ᵐ m ∂mu, n1' m p.2 = ENNReal.ofReal k⁻¹ * n1 m p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ae_of_ae_prod h2)
  rw [mu_prod] at h3
  filter_upwards [h3, h.second, h'.second] with p hp s s'
  have i : ∫⁻ m, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1' m p.2 ∂mu =
      ENNReal.ofReal k⁻¹ * ∫⁻ m, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1 m p.2 ∂mu := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hp] with m hm
    rw [hm, mul_left_comm]
  have hc := h.pos
  rw [s', s, i, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h'.pos.le, ← ENNReal.ofReal_mul hk.le, e]
  congr 2
  field_simp

/-- **`S42.Q10_masses`**, no hypotheses. -/
theorem Q10_masses_of : S42.Q10_masses := by
  intro n1 n3 n1' n3' c c' h h'
  have hc := h.pos
  have hc' := h'.pos
  have hk : 0 < √(c' / c) := Real.sqrt_pos.2 (div_pos hc' hc)
  have e : c' = √(c' / c) ^ 2 * c := by
    rw [Real.sq_sqrt (div_pos hc' hc).le, div_mul_cancel₀ _ hc.ne']
  refine ⟨√(c' / c), hk, e, ?_⟩
  filter_upwards [n3_eq h h' hk e, n1_eq h h' hk e] with p a b
  exact ⟨a, b⟩

end CriticalFK.P451
