import MoT.S24N8A
import MoT.S04C1A

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real

namespace CriticalFK.P63
open MoT MoT.Anc MoT.S04B2 MoT.Pf.S24_N7

/-- Dividing the variance-two path by `sqrt 2` gives variance one. -/
def scalePath (X : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => X t / √2, by fun_prop⟩

theorem measurable_scalePath : Measurable scalePath :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (continuous_eval_const t).measurable.div_const _

theorem scalePath_shift (s : ℝ) (X : C(ℝ, ℝ)) :
    scalePath (shiftC s X) = shiftC s (scalePath X) := rfl

theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem condPos_scale (a : ℝ) (b : Fin 3 → MoT.HalfPath) (t : ℝ≥0) :
    condPos 2 (√2 * a) b t / √2 = condPos 1 a b t := by
  unfold condPos
  rw [Real.sqrt_one, one_mul, one_mul, one_mul]
  have he : (√2 * b 0 t + √2 * a * (t : ℝ)) ^ 2 +
      2 * b 1 t ^ 2 + 2 * b 2 t ^ 2 =
      2 * ((b 0 t + a * (t : ℝ)) ^ 2 + b 1 t ^ 2 + b 2 t ^ 2) := by
    nlinarith [sqrt_two_sq]
  rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_div_cancel_left₀ _ sqrt_two_pos.ne'

theorem hat_scale (a : ℝ) (b : TwoSided) (t : ℝ) :
    hat 2 (√2 * a) b t / √2 = hat 1 a b t := by
  unfold hat
  split_ifs <;> rw [neg_div, condPos_scale]

theorem exc_scale (a : ℝ) (q : TwoSided × ℝ) (t : ℝ) :
    exc 2 (√2 * a) q t / √2 = exc 1 a (q.1, q.2 / √2) t := by
  simp only [exc, add_div, hat_scale]

theorem scaled_chi (a u : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) :
    scalePath (chi (tri (√2 * a)) (u, w)) t = u / √2 + w t - a * |t| := by
  change (u + √2 * w t + -(√2 * a * |t|)) / √2 = _
  field_simp [sqrt_two_pos.ne']
  <;> ring

/-- Translation invariance of the lifted variance-one law, for every slope. -/
theorem scaled_lam_shift (a s : ℝ) {F : C(ℝ, ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ X, F (shiftC s (scalePath X)) ∂MoT.S24N8A.lam (√2 * a) =
      ∫⁻ X, F (scalePath X) ∂MoT.S24N8A.lam (√2 * a) :=
  MoT.S24N8A.lam_shift (√2 * a) s (hF.comp measurable_scalePath)

end CriticalFK.P63
