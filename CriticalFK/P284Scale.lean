import CriticalFK.S41StatementsBeads
import CriticalFK.P285Bead
import MoT.S04C3B
import MoT.S04C3I

/-! P284: the integral over the bead measure (shape and height), the law of a length: density `(2/γ) E[p^b] z^{-1-b}`, `b = rate γ W`.
(The same computation as in `P287Scale`, kept here so that the files of P284 stand alone.) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

/-- Borel functions of a field which scale as a length. -/
structure Hom (γ : ℝ) (p : HField → ℝ≥0∞) : Prop where
  meas : Measurable p
  scale : ∀ h c, p (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) * p h

theorem hom_len (γ : ℝ) (s : Side) : Hom γ (len γ s) := ⟨P285.measurable_len γ s, P285.len_shift γ s⟩
theorem ae_bead_shift (γ W : ℝ) : ∀ᵐ ω ∂noise, ∀ m : ℝ, beadOf γ (wedgeDrift γ W) 2 (ω, m) = shift (beadShape γ W ω) m :=
  (SRO3.ae_good_sample latH).mono fun ω h m => by
    have h1 := S04C3.bead_shift (γ := γ) (v := 2) (by norm_num) (c := wedgeDrift γ W) h 0 m
    rw [zero_add] at h1
    exact h1.symm

theorem lint_heightLaw (c : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ m, G m ∂heightLaw c = ∫⁻ m, ENNReal.ofReal (Real.exp (-c * m)) * G m := by
  unfold heightLaw
  exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG

theorem lint_beadLaw (γ W : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂beadLaw γ W = ∫⁻ ω, (∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-wedgeDrift γ W * m)) *
      F (beadOf γ (wedgeDrift γ W) 2 (ω, m))) ∂noise := by
  have h0 := aemeasurable_beadOf γ W
  unfold beadLaw
  rw [lintegral_map' hF.aemeasurable h0, lintegral_prod (fun q => F (beadOf γ (wedgeDrift γ W) 2 q)) (hF.comp_aemeasurable h0)]
  have h1 := Measure.ae_ae_of_ae_prod h0.ae_eq_mk
  refine lintegral_congr_ae (h1.mono fun ω hω => ?_)
  have h2 : Measurable fun m : ℝ => F (h0.mk _ (ω, m)) := hF.comp (h0.measurable_mk.comp measurable_prodMk_left)
  have e1 : (fun m : ℝ => F (beadOf γ (wedgeDrift γ W) 2 (ω, m))) =ᵐ[heightLaw (wedgeDrift γ W)] fun m => F (h0.mk _ (ω, m)) :=
    hω.mono fun m hm => congrArg F hm
  have hd : Measurable fun m : ℝ => ENNReal.ofReal (Real.exp (-wedgeDrift γ W * m)) := by fun_prop
  have hac : (volume : Measure ℝ) ≪ heightLaw (wedgeDrift γ W) :=
    withDensity_absolutelyContinuous' hd.aemeasurable (.of_forall fun m => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  show ∫⁻ m, F (beadOf γ (wedgeDrift γ W) 2 (ω, m)) ∂heightLaw (wedgeDrift γ W) = _
  rw [lintegral_congr_ae e1, lint_heightLaw _ h2]
  exact lintegral_congr_ae ((hac.ae_eq e1).mono fun m hm =>
    congrArg (fun y => ENNReal.ofReal (Real.exp (-wedgeDrift γ W * m)) * y) (Eq.symm hm))

/-- The integral over the height, for one shape. -/
theorem lint_height {γ c x : ℝ} (hγ : 0 < γ) (hx : 0 < x) (F : ℝ≥0∞ → ℝ≥0∞) :
    ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-c * m)) * F (ENNReal.ofReal (Real.exp (γ / 2 * m) * x)) =
      ENNReal.ofReal (2 / γ * x ^ (2 * c / γ)) * ∫⁻ z in Ioi 0, F (ENNReal.ofReal z) * ENNReal.ofReal (z ^ (-1 - 2 * c / γ)) := by
  set b := 2 * c / γ with hb
  have hcb : c = γ / 2 * b := by rw [hb]; field_simp
  let φ : ℝ → ℝ := fun m => Real.exp (γ / 2 * m) * x
  have hφ : ∀ m, HasDerivAt φ (γ / 2 * φ m) m := fun m => by
    have h1 := ((hasDerivAt_id m).const_mul (γ / 2)).exp.mul_const x
    refine h1.congr_deriv ?_
    simp only [φ, id, mul_one]; ring
  have hpos : ∀ m, 0 < φ m := fun m => mul_pos (Real.exp_pos _) hx
  have himg : φ '' univ = Ioi 0 := by
    ext z
    simp only [image_univ, mem_range, mem_Ioi]
    refine ⟨fun ⟨m, hm⟩ => hm ▸ hpos m, fun hz => ⟨2 / γ * Real.log (z / x), ?_⟩⟩
    simp only [φ]
    rw [show γ / 2 * (2 / γ * Real.log (z / x)) = Real.log (z / x) by field_simp, Real.exp_log (div_pos hz hx)]
    field_simp
  have hinj : InjOn φ univ := fun a _ a' _ h => by
    have h1 := Real.exp_injective (mul_right_cancel₀ hx.ne' h)
    exact mul_left_cancel₀ (by positivity : γ / 2 ≠ 0) h1
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun m _ => (hφ m).hasDerivWithinAt) hinj
    fun z => F (ENNReal.ofReal z) * ENNReal.ofReal (z ^ (-1 - b))
  rw [himg] at h
  rw [h, Measure.restrict_univ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun m => ?_
  rw [show F (ENNReal.ofReal (φ m)) * ENNReal.ofReal (φ m ^ (-1 - b)) = ENNReal.ofReal (φ m ^ (-1 - b)) * F (ENNReal.ofReal (φ m))
    from mul_comm _ _, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h3 : φ m ^ (-1 - b) = (φ m)⁻¹ * (φ m ^ b)⁻¹ := by
    rw [show (-1 - b : ℝ) = -1 + -b by ring, Real.rpow_add (hpos m), Real.rpow_neg_one, Real.rpow_neg (hpos m).le]
  have h4 : φ m ^ b = Real.exp (c * m) * x ^ b := by
    simp only [φ]
    rw [Real.mul_rpow (Real.exp_pos _).le hx.le, ← Real.exp_mul, hcb]; congr 2; ring
  rw [abs_of_pos (mul_pos (by positivity) (hpos m)), h3, h4, neg_mul, Real.exp_neg]
  have := (hpos m).ne'
  have := (Real.exp_pos (c * m)).ne'
  have := (Real.rpow_pos_of_pos hx b).ne'
  field_simp

/-- The moment of order `rate` of a function of the shape. -/
def mom (γ W : ℝ) (p : HField → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ω, p (beadShape γ W ω) ^ rate γ W ∂noise

/-- **The law of a length**: density `(2/γ) E[p^b] z^{-1-b}`. -/
theorem lint_hom {γ W : ℝ} (hγ : 0 < γ) {p : HField → ℝ≥0∞} (hp : Hom γ p)
    (h0 : ∀ᵐ ω ∂noise, 0 < p (beadShape γ W ω) ∧ p (beadShape γ W ω) < ⊤) {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (p h) ∂beadLaw γ W =
      ENNReal.ofReal (2 / γ) * mom γ W p * ∫⁻ z in Ioi 0, F (ENNReal.ofReal z) * ENNReal.ofReal (z ^ (-1 - rate γ W)) := by
  rw [lint_beadLaw γ W (F := fun h => F (p h)) (hF.comp hp.meas)]
  have hfin : ∀ ω, (0 < p (beadShape γ W ω) ∧ p (beadShape γ W ω) < ⊤) → (∀ m : ℝ, beadOf γ (wedgeDrift γ W) 2 (ω, m) = shift (beadShape γ W ω) m) →
      ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-wedgeDrift γ W * m)) * F (p (beadOf γ (wedgeDrift γ W) 2 (ω, m))) =
        ENNReal.ofReal (2 / γ) * p (beadShape γ W ω) ^ rate γ W *
          ∫⁻ z in Ioi 0, F (ENNReal.ofReal z) * ENNReal.ofReal (z ^ (-1 - rate γ W)) := by
    intro ω ⟨h1, h2⟩ h3
    have hx := ENNReal.toReal_pos h1.ne' h2.ne
    have h4 := lint_height (c := wedgeDrift γ W) hγ hx F
    unfold rate
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_toReal h2.ne] at h4
    rw [← h4]
    refine lintegral_congr fun m => ?_
    rw [h3 m, hp.scale, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal h2.ne]
  rw [lintegral_congr_ae ((h0.and (ae_bead_shift γ W)).mono fun ω h => hfin ω h.1 h.2)]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  by_cases hI : ∫⁻ z in Ioi 0, F (ENNReal.ofReal z) * ENNReal.ofReal (z ^ (-1 - rate γ W)) = ⊤
  · rw [hI]
    by_cases hm : mom γ W p = 0
    · have h5 : ∀ᵐ ω ∂noise, False := by
        have hn : AEMeasurable (fun ω => p (beadShape γ W ω) ^ rate γ W) noise :=
          (hp.meas.comp_aemeasurable (S04C3.aem_zero latH γ (by norm_num) (wedgeDrift γ W))).pow_const _
        filter_upwards [(lintegral_eq_zero_iff' hn).1 hm, h0] with ω h6 h7
        exact (ENNReal.rpow_pos h7.1 h7.2.ne).ne' h6
      exact absurd (measure_univ (μ := noise)) (by rw [ae_iff] at h5; simp at h5)
    · rw [ENNReal.mul_top hm]
      refine Eq.trans (lintegral_congr_ae (h0.mono fun ω h => ENNReal.mul_top (ENNReal.rpow_pos h.1 h.2.ne).ne')) ?_
      simp
  · rw [lintegral_mul_const' _ _ hI]; rfl

end CriticalFK.P284
