import IGBlueprint.Lib.N22_1FinInv

/-! P1208: weights of the field modulo a period which do not see one Cameron-Martin direction
are closed under products. This multiplies the two conditional probabilities given the field. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open scoped Real ENNReal
namespace CriticalFK.P1208

variable {r : ℝ} {U : Opens ℂ}

/-- The converse of `shift_invariant`: a weight which is unchanged by all real shifts transforms
the characters as the constant weight. -/
theorem dirInv_of_shift (hr : 0 < r) (θ : zsSub (U : Set ℂ)) {b : WPField r → ℂ}
    (hb : Measurable b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C)
    (h : ∀ s : ℝ, ∀ᵐ x ∂wpField r, b (slide (dirFld ⊤ θ s) x) = b x) :
    DirInv (wpField r) b θ := by
  intro t χ hχ
  have hW := (isWPField_wpField hr).1
  have hcm := N21_2Fin.measurable_character (V := ⊤) hr hχ
  set c := ∫ x, x.character χ * b x ∂wpField r with hc
  have hreal : ∀ s : ℝ, ∫ x, x.character χ * b x * Complex.exp (s * dirCoord θ x) ∂wpField r =
      c * Complex.exp ((gradEnergy θ.1 / 2 : ℝ) * (s : ℂ) ^ 2 +
        (Complex.I * (∫ z, χ z * θ.1 z : ℝ)) * s) := by
    intro s
    have hS := measurable_slide (V := ⊤) hr (dirFld ⊤ θ s)
    have h1 := integral_tiltW (r := r) hr θ s (f := fun x => x.character χ * b x)
    have h0 : ∫ x, x.character χ * b x ∂(wpField r).map (slide (dirFld ⊤ θ s)) =
        ∫ x, (slide (dirFld ⊤ θ s) x).character χ * b (slide (dirFld ⊤ θ s) x) ∂wpField r :=
      integral_map hS.aemeasurable (f := fun x => x.character χ * b x)
        (hcm.mul hb).aestronglyMeasurable
    rw [← map_slide hr, h0] at h1
    have h2 : ∫ x, (slide (dirFld ⊤ θ s) x).character χ * b (slide (dirFld ⊤ θ s) x) ∂wpField r =
        cis (dirFld ⊤ θ s χ) * c := by
      rw [hc, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h s] with x hx
      rw [hx, character_slide hr _ x hχ, mul_assoc]
    rw [h2, dirFld_apply] at h1
    have h3 : (Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)) : ℂ) * Real.exp (s ^ 2 * gradEnergy θ.1 / 2) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have h4 := congrArg (· * (Real.exp (s ^ 2 * gradEnergy θ.1 / 2) : ℂ)) h1
    simp only [mul_assoc, h3, mul_one] at h4
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h4.symm.trans ?_)
    · show _ = _
      push_cast; ring
    · rw [mul_left_comm]
      congr 1
      rw [Complex.ofReal_exp]
      unfold cis
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
  have h5 := exp_of_real (μ := wpField r) (X := dirCoord θ)
    (f := fun x => x.character χ * b x) (measurable_dirCoord hr θ).aemeasurable
    (integrable_exp_dir hr θ) (hcm.mul hb).aestronglyMeasurable (C := C)
    (Eventually.of_forall fun x => by rw [norm_mul, norm_character, one_mul]; exact hC x)
    hreal (t * Complex.I)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h5.trans ?_)
  · show x.character (χ + t • lapT θ) * b x = _
    rw [character_add, character_dir]
    have e : cis (t * dirCoord θ x) = Complex.exp (t * Complex.I * dirCoord θ x) := by
      unfold cis; congr 1; push_cast; ring
    rw [e]; ring
  · rw [mul_comm]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring

/-- **Products of weights which do not see `θ`.** -/
theorem dirInv_mul (hr : 0 < r) (θ : zsSub (U : Set ℂ)) {b c : WPField r → ℂ}
    (hb : Measurable b) (hc : Measurable c) {B C : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (hC : ∀ x, ‖c x‖ ≤ C)
    (h1 : DirInv (wpField r) b θ) (h2 : DirInv (wpField r) c θ) :
    DirInv (wpField r) (fun x => b x * c x) θ := by
  refine dirInv_of_shift hr θ (hb.mul hc) (C := B * C) (fun x => ?_) fun s => ?_
  · rw [norm_mul]
    exact mul_le_mul (hB x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))
  · filter_upwards [shift_invariant hr θ hb hB h1 s, shift_invariant hr θ hc hC h2 s] with x a b
    rw [a, b]

end CriticalFK.P1208
