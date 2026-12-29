import CriticalFK.P63Insertion

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63
open MoT MoT.Anc MoT.Pf.S24_N7 MoT.S06O2

abbrev cp (a : ℝ) (p : ℝ × C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  scalePath (chi (tri (√2 * a)) p)

theorem measurable_cp (a : ℝ) : Measurable (cp a) :=
  measurable_scalePath.comp (meas_chi _)

theorem good_cp (a u : ℝ) {w : C(ℝ, ℝ)} (hw : GoodPath w) : GoodPath (cp a (u, w)) :=
  good_scale (good_chi hw _ _)

def pv (γ a v u : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  MoT.S24N8A.tw (γ / 2) v (shiftC v (cp (a - γ / 2) (u, w)))

theorem measurable_pv (γ a v u : ℝ) : Measurable (pv γ a v u) :=
  (MoT.S24N8A.measurable_tw _ _).comp ((meas_shiftC v).comp
    ((measurable_cp _).comp measurable_prodMk_left))

theorem good_pv (γ a v u : ℝ) {w : C(ℝ, ℝ)} (hw : GoodPath w) :
    GoodPath (pv γ a v u w) := good_tw (good_shift (good_cp _ _ hw) v) _ _

def root (γ a u : ℝ) (x : ℂ) (p : C(ℝ, ℝ) × PlaneField) : PlaneField :=
  fl γ (cp a (u, p.1), p.2) + regular ⊤ (ins γ x)

theorem measurable_root (γ a u : ℝ) (x : ℂ) : Measurable (root γ a u x) :=
  (Lib.N25_2.measurable_add_fld _).comp ((measurable_fl γ).comp
    (((measurable_cp _).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))

theorem seen_root (γ a u : ℝ) {x : ℂ} (hx : x ≠ 0) (hv : 0 ≤ Real.log ‖x‖)
    {w : C(ℝ, ℝ)} (hw : GoodPath w) (Y : PlaneField) :
    chg γ ⊤ (mulChart x) (root γ a u x (w, Y)) =
      fl γ (pv γ a (Real.log ‖x‖) u w, latMul x Y) + regular ⊤ (ins γ 1) := by
  have h1 := (MoT.SRO3.locInt_rad γ (good_cp a u hw))
  have h2 := (MoT.SRO3.locInt_rad γ (good_pv γ a (Real.log ‖x‖) u hw))
  unfold MoT.SRO3.rad at h1 h2
  have hi1 := locInt_ins γ x
  have hi2 := locInt_ins γ 1
  unfold root
  rw [fl_eq γ (good_cp a u hw), fl_eq γ (good_pv γ a (Real.log ‖x‖) u hw)]
  unfold radField
  rw [add_assoc, add_assoc, ← MoT.S03S2.reg_add (h1.locallyIntegrableOn _) (hi1.locallyIntegrableOn _),
    ← MoT.S03S2.reg_add (h2.locallyIntegrableOn _) (hi2.locallyIntegrableOn _)]
  apply chg_reg hx γ Y (h1.add hi1) (h2.add hi2)
  filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume (1 : ℂ)] with z hz hz1
  have hl : Real.log ‖x * z‖ = Real.log ‖z‖ + Real.log ‖x‖ := by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hz), add_comm]
  change cp a (u, w) (Real.log ‖x * z‖) - Q γ * Real.log ‖x * z‖ + ins γ x (x * z) +
    Q γ * Real.log ‖x‖ =
    cp (a - γ / 2) (u, w) (Real.log ‖z‖ + Real.log ‖x‖) +
      (γ / 2 * Real.log ‖x‖ - γ / 2 * |Real.log ‖z‖|) - Q γ * Real.log ‖z‖ + ins γ 1 z
  rw [ins_mul γ hx hv hz hz1, hl, scaled_chi, scaled_chi]
  ring

def psi (γ : ℝ) (F : PlaneField × ℂ → ℝ≥0∞) (X : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ∫⁻ Y, F (fl γ (X, Y) + regular ⊤ (ins γ 1), 1) ∂Lt

theorem measurable_psi {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (γ : ℝ) :
    Measurable (psi γ F) := by
  have h : Measurable fun p : C(ℝ, ℝ) × PlaneField =>
      F (fl γ p + regular ⊤ (ins γ 1), 1) :=
    hF.comp (((Lib.N25_2.measurable_add_fld _).comp (measurable_fl γ)).prodMk measurable_const)
  exact h.lintegral_prod_right'

theorem root_mean_eq {γ : ℝ} (a u : ℝ) {x : ℂ} (hx : x ≠ 0) (hv : 0 ≤ Real.log ‖x‖)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F) :
    ∫⁻ p, F (root γ a u x p, x) ∂muW.prod Lt =
      ∫⁻ w, psi γ F (pv γ a (Real.log ‖x‖) u w) ∂muW := by
  let K : C(ℝ, ℝ) × PlaneField → ℝ≥0∞ := fun p =>
    F (fl γ (pv γ a (Real.log ‖x‖) u p.1, p.2) + regular ⊤ (ins γ 1), 1)
  have hK : Measurable K := hF.comp
    (((Lib.N25_2.measurable_add_fld _).comp ((measurable_fl γ).comp
      (((measurable_pv _ _ _ _).comp measurable_fst).prodMk measurable_snd))).prodMk measurable_const)
  have hp := (MeasurePreserving.id muW).prod (mp_latMul hx)
  have he : ∀ᵐ p ∂muW.prod Lt, F (root γ a u x p, x) = K (p.1, latMul x p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_good_muW] with p hp
    have hc := hC (root γ a u x p) x x hx
    rw [div_self hx, seen_root γ a u hx hv hp] at hc
    exact hc.symm
  rw [lintegral_congr_ae he]
  change (∫⁻ p, K (Prod.map id (latMul x) p) ∂muW.prod Lt) = _
  rw [hp.lintegral_comp hK, lintegral_prod _ hK.aemeasurable]
  rfl

end CriticalFK.P63
