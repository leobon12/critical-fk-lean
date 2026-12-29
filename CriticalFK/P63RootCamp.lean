import CriticalFK.P63ShiftRoot

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63
open MoT MoT.Anc MoT.Pf.S24_N7

theorem measurable_mean (γ a u : ℝ) : Measurable (mean γ a u) := by
  unfold mean
  fun_prop

theorem measurable_regins (γ : ℝ) : Measurable fun x => regular ⊤ (ins γ x) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [MoT.S03S2.reg_apply ((locInt_ins γ _).locallyIntegrableOn _)]
  have h : Measurable fun p : ℂ × ℂ => ins γ p.1 p.2 * φ p.2 := by
    simp only [ins_formula]
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_root_joint (γ a : ℝ) :
    Measurable fun p : (ℝ × ℂ) × (C(ℝ, ℝ) × PlaneField) => root γ a p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : (ℝ × ℂ) × (C(ℝ, ℝ) × PlaneField) =>
      fl γ (cp a (p.1.1, p.2.1), p.2.2) :=
    (measurable_fl γ).comp (((measurable_cp a).comp
      (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  have h2 := (measurable_regins γ).comp (measurable_fst.snd : Measurable fun p :
    (ℝ × ℂ) × (C(ℝ, ℝ) × PlaneField) => p.1.2)
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact ((MoT.S03F1.measurable_eval φ).comp h1).add ((MoT.S03F1.measurable_eval φ).comp h2)

theorem measurable_root_mean (γ a : ℝ) {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : ℝ × ℂ => ∫⁻ q, F (root γ a p.1 p.2 q, p.2) ∂muW.prod Lt :=
  (hF.comp ((measurable_root_joint γ a).prodMk measurable_fst.snd)).lintegral_prod_right'

theorem root_frl (γ a u : ℝ) (x : ℂ) {w : C(ℝ, ℝ)} (hw : MoT.S06O2.GoodPath w) (Y : PlaneField) :
    frl (w, Y) + regular ⊤ (fun z => mean γ a (u / √2) z + ins γ x z) =
      root γ a u x (w, Y) := by
  rw [MoT.S03S2.reg_add ((locInt_mean γ a _).locallyIntegrableOn _)
    ((locInt_ins γ x).locallyIntegrableOn _), ← add_assoc, ← fl_frl γ a u hw]
  rfl

theorem weight_at_mark {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a u : ℝ) {x : ℂ}
    (hx : x ∈ band) :
    γ * mean γ a (u / √2) x + γ ^ 2 * gp x x / 2 =
      γ / √2 * u + (-γ * (a - γ / 2) - 2) * Real.log ‖x‖ := by
  have hv := Real.log_nonneg hx.1
  have hp := posLog_identity (norm_pos_iff.2 (band_ne_zero hx))
  rw [abs_of_nonneg hv] at hp
  have hQ : γ * Q γ = 2 + γ ^ 2 / 2 := by
    unfold Q QuantumZipper.Qc
    field_simp [hγ.1.ne']
  unfold mean gp
  rw [abs_of_nonneg hv]
  linear_combination γ ^ 2 * hp / 2 - Real.log ‖x‖ * hQ

theorem camp_one {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a u : ℝ)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ G, J γ F (G + regular ⊤ (mean γ a (u / √2))) ∂fr =
      ∫⁻ x in band, ENNReal.ofReal (Real.exp
        (γ / √2 * u + (-γ * (a - γ / 2) - 2) * Real.log ‖x‖)) *
          ∫⁻ p, F (root γ a u x p, x) ∂muW.prod Lt := by
  rw [camp_plane hγ (continuousOn_mean _ _ _) (locInt_mean _ _ _) (measurable_mean _ _ _) hF]
  apply setLIntegral_congr_fun measurableSet_band
  intro x hx
  dsimp only
  rw [weight_at_mark hγ a u hx]
  congr 1
  have hΦ : Measurable fun G : PlaneField =>
      F (G + regular ⊤ (fun z => mean γ a (u / √2) z + ins γ x z), x) :=
    hF.comp ((Lib.N25_2.measurable_add_fld _).prodMk measurable_const)
  change (∫⁻ G, F (G + regular ⊤ (fun z => mean γ a (u / √2) z + ins γ x z), x) ∂fr) = _
  rw [law_frl hΦ]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_good_muW] with p hp
  rw [root_frl γ a u x hp]

end CriticalFK.P63
