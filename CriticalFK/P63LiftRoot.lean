import CriticalFK.P63RootCamp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63
open MoT MoT.Anc MoT.Pf.S24_N7

def bandMass : ℝ≥0∞ := ∫⁻ x in band, ENNReal.ofReal (Real.exp (-2 * Real.log ‖x‖))

def campWeight (γ a : ℝ) (F : PlaneField × ℂ → ℝ≥0∞) (p : ℝ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ / √2 * p.1 + (-γ * (a - γ / 2) - 2) * Real.log ‖p.2‖)) *
    ∫⁻ q, F (root γ a p.1 p.2 q, p.2) ∂muW.prod Lt

theorem measurable_campWeight (γ a : ℝ) {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (campWeight γ a F) := by
  have h : Measurable fun p : ℝ × ℂ =>
      ENNReal.ofReal (Real.exp (γ / √2 * p.1 + (-γ * (a - γ / 2) - 2) * Real.log ‖p.2‖)) := by fun_prop
  exact h.mul (measurable_root_mean γ a hF)

theorem lift_inner (γ a u : ℝ) {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, ∫⁻ Y, J γ F (fl γ (cp a (u, w), Y)) ∂Lt ∂muW =
      ∫⁻ G, J γ F (G + regular ⊤ (mean γ a (u / √2))) ∂fr := by
  have mJ := measurable_J hF γ
  have mΦ : Measurable fun G : PlaneField => J γ F (G + regular ⊤ (mean γ a (u / √2))) :=
    mJ.comp (Lib.N25_2.measurable_add_fld _)
  have m4 : Measurable fun p : C(ℝ, ℝ) × PlaneField => J γ F (fl γ (cp a (u, p.1), p.2)) :=
    mJ.comp ((measurable_fl γ).comp
      (((measurable_cp a).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  rw [law_frl mΦ, ← lintegral_prod _ m4.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_good_muW] with p hp
  rw [fl_frl γ a u hp]

theorem lift_J (γ : ℝ) {a : ℝ} (ha : 0 < a)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, ∫⁻ Y, J γ F (fl γ (scalePath X, Y)) ∂Lt ∂liftLaw (√2 * a) =
      ENNReal.ofReal (√2 * a)⁻¹ * ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(√2 * a * u))) *
        ∫⁻ G, J γ F (G + regular ⊤ (mean γ a (u / √2))) ∂fr := by
  have mJ := measurable_J hF γ
  have m1 : Measurable fun p : C(ℝ, ℝ) × PlaneField => J γ F (fl γ (scalePath p.1, p.2)) :=
    mJ.comp ((measurable_fl γ).comp ((measurable_scalePath.comp measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun X => ∫⁻ Y, J γ F (fl γ (scalePath X, Y)) ∂Lt := m1.lintegral_prod_right'
  have m3 : Measurable fun p : ℝ × C(ℝ, ℝ) => ∫⁻ Y, J γ F (fl γ (cp a p, Y)) ∂Lt :=
    m2.comp (meas_chi _)
  rw [liftLaw_eq, lintegral_map m2 (meas_chi _), lintegral_prod _ m3.aemeasurable,
    MoT.S24N8A.lint_expLift (mul_pos sqrt_two_pos ha) m3.lintegral_prod_right']
  simp only [lift_inner γ a _ hF]

theorem height_at_mark (γ a : ℝ) {x : ℂ} (hx : x ∈ band)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F) :
    (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(√2 * a * u))) * campWeight γ a F (u, x)) =
      ENNReal.ofReal (Real.exp (-2 * Real.log ‖x‖)) * right γ a 1 F := by
  have hr := right_at_mark γ a (band_ne_zero hx) (Real.log_nonneg hx.1) hF hC
  have e : ENNReal.ofReal (Real.exp (-2 * Real.log ‖x‖)) * right γ a 1 F =
      ENNReal.ofReal (Real.exp ((-γ * (a - γ / 2) - 2) * Real.log ‖x‖)) * right γ a x F := by
    rw [hr, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  rw [e]
  unfold right campWeight
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 3
  ring

theorem integrated_camp {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a : ℝ)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F) :
    (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(√2 * a * u))) *
      ∫⁻ G, J γ F (G + regular ⊤ (mean γ a (u / √2))) ∂fr) = bandMass * right γ a 1 F := by
  have mW := measurable_campWeight γ a hF
  have mE : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-(√2 * a * u))) := by fun_prop
  have p1 (u : ℝ) : ENNReal.ofReal (Real.exp (-(√2 * a * u))) *
      (∫⁻ x in band, campWeight γ a F (u, x)) =
        ∫⁻ x in band, ENNReal.ofReal (Real.exp (-(√2 * a * u))) * campWeight γ a F (u, x) :=
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have m5 : Measurable fun p : ℝ × ℂ =>
      ENNReal.ofReal (Real.exp (-(√2 * a * p.1))) * campWeight γ a F p :=
    (mE.comp measurable_fst).mul mW
  simp only [camp_one hγ a _ hF]
  change (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(√2 * a * u))) *
    ∫⁻ x in band, campWeight γ a F (u, x)) = _
  simp only [p1]
  rw [lintegral_lintegral_swap m5.aemeasurable,
    setLIntegral_congr_fun measurableSet_band (fun x hx => height_at_mark γ a hx hF hC)]
  have m6 : Measurable fun x : ℂ => ENNReal.ofReal (Real.exp (-2 * Real.log ‖x‖)) := by fun_prop
  exact lintegral_mul_const _ m6

theorem left_final {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F) :
    ∫⁻ h, ∫⁻ x, F (h, x) ∂planeArea γ h ∂sphereField γ (4 - γ ^ 2) =
      ENNReal.ofReal (√2 * coneDrift γ (4 - γ ^ 2))⁻¹ * bandMass *
        right γ (coneDrift γ (4 - γ ^ 2)) 1 F := by
  rw [left_eq hγ hF hC, lift_J γ (sphere_drift_pos hγ) hF, integrated_camp hγ _ hF hC, mul_assoc]

end CriticalFK.P63
