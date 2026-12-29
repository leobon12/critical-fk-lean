import CriticalFK.P63RootCharts

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63
open MoT MoT.Anc MoT.Pf.S24_N7

def right (γ a : ℝ) (x : ℂ) (F : PlaneField × ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / √2 - √2 * a) * u)) *
    ∫⁻ p, F (root γ a u x p, x) ∂muW.prod Lt

theorem right_eq (γ a : ℝ) {x : ℂ} (hx : x ≠ 0) (hv : 0 ≤ Real.log ‖x‖)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F) :
    right γ a x F = ENNReal.ofReal (Real.exp (γ * (a - γ / 2) * Real.log ‖x‖)) *
      ∫⁻ X, psi γ F (MoT.S24N8A.tw (γ / 2) 0 (scalePath X))
        ∂MoT.S24N8A.lam (√2 * (a - γ / 2)) := by
  let v := Real.log ‖x‖
  let α := √2 * (a - γ / 2)
  have hψ := measurable_psi hF γ
  have m1 : Measurable fun X => psi γ F (MoT.S24N8A.tw (γ / 2) v X) :=
    hψ.comp (MoT.S24N8A.measurable_tw _ _)
  have m1' : Measurable fun X => psi γ F (MoT.S24N8A.tw (γ / 2) v (shiftC v (scalePath X))) :=
    m1.comp ((meas_shiftC v).comp measurable_scalePath)
  have m0 : Measurable fun X => psi γ F (MoT.S24N8A.tw (γ / 2) 0 (scalePath X)) :=
    (hψ.comp (MoT.S24N8A.measurable_tw _ _)).comp measurable_scalePath
  have mp1 : Measurable fun p : ℝ × C(ℝ, ℝ) =>
      psi γ F (MoT.S24N8A.tw (γ / 2) v (shiftC v (scalePath (chi (tri α) p)))) :=
    m1'.comp (meas_chi (tri α))
  have mu : Measurable fun u => ∫⁻ w, psi γ F
      (MoT.S24N8A.tw (γ / 2) v (shiftC v (scalePath (chi (tri α) (u, w))))) ∂muW :=
    mp1.lintegral_prod_right'
  have ms : Measurable fun X => psi γ F (MoT.S24N8A.tw (γ / 2) v (scalePath X)) :=
    m1.comp measurable_scalePath
  have hex : γ / √2 - √2 * a = -α := by
    dsimp [α]
    field_simp [sqrt_two_pos.ne']
    rw [sqrt_two_sq]
    ring
  have h1 : right γ a x F =
      ∫⁻ X, psi γ F (MoT.S24N8A.tw (γ / 2) v (shiftC v (scalePath X))) ∂MoT.S24N8A.lam α := by
    unfold right MoT.S24N8A.lam
    simp only [root_mean_eq a _ hx hv hF hC]
    rw [lintegral_map m1' (meas_chi _), lintegral_prod _ mp1.aemeasurable,
      MoT.S24N8A.lint_eL α mu]
    apply lintegral_congr
    intro u
    rw [hex, neg_mul]
    rfl
  rw [h1, scaled_lam_shift (a - γ / 2) v m1]
  rw [MoT.S24N8A.lint_lam (√2 * (a - γ / 2)) ms, MoT.S24N8A.lint_lam (√2 * (a - γ / 2)) m0,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  have m2 : Measurable fun u => psi γ F (MoT.S24N8A.tw (γ / 2) 0 (cp (a - γ / 2) (u, w))) :=
    m0.comp ((meas_chi _).comp measurable_prodMk_right)
  have h2 := MoT.S24N8A.eL_add α (√2 * (γ / 2 * v)) m2
  have e : α * (√2 * (γ / 2 * v)) = γ * (a - γ / 2) * v := by
    dsimp [α]
    calc
      _ = (√2) ^ 2 * (γ * (a - γ / 2) * v) / 2 := by ring
      _ = _ := by rw [sqrt_two_sq]; ring
  rw [e] at h2
  rw [← h2]
  refine lintegral_congr fun u => congrArg (psi γ F) ?_
  ext t
  change cp (a - γ / 2) (u, w) t + (γ / 2 * v - γ / 2 * |t|) =
    cp (a - γ / 2) (u + √2 * (γ / 2 * v), w) t + (γ / 2 * 0 - γ / 2 * |t|)
  rw [scaled_chi, scaled_chi]
  field_simp [sqrt_two_pos.ne']
  ring

theorem right_at_mark (γ a : ℝ) {x : ℂ} (hx : x ≠ 0) (hv : 0 ≤ Real.log ‖x‖)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F) :
    right γ a x F = ENNReal.ofReal (Real.exp (γ * (a - γ / 2) * Real.log ‖x‖)) * right γ a 1 F := by
  rw [right_eq γ a hx hv hF hC, right_eq γ a one_ne_zero (by simp) hF hC]
  simp

end CriticalFK.P63
