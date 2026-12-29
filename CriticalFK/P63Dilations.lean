import CriticalFK.P63RadialMeasure

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real

namespace CriticalFK.P63
open MoT MoT.S04B2 MoT.Pf.S24_N7 MoT.S06O2

abbrev Lt : Measure PlaneField := gaussField ⊤ latC

def seen (γ s : ℝ) (h : PlaneField) : PlaneField :=
  chg γ ⊤ (mulChart (Real.exp s : ℝ)) h

theorem conf_e (s : ℝ) : Conf (mulChart (Real.exp s : ℝ)) ⊤ ⊤ :=
  conf_mul_plane (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne')

theorem measurable_seen (γ : ℝ) : Measurable fun q : PlaneField × ℝ => seen γ q.2 q.1 := by
  refine MoT.S05M6.measurable_chg_family γ conf_e fun z _ => ?_
  have h : Continuous fun s : ℝ => ((Real.exp s : ℝ) : ℂ) * z := by fun_prop
  exact h.measurable

def lat (s : ℝ) (Y : PlaneField) : PlaneField :=
  MoT.S03F1.comp ⊤ (mulChart (Real.exp s : ℝ)) Y

theorem mp_lat (s : ℝ) : MeasurePreserving (lat s) Lt Lt :=
  ⟨MoT.S03F1.measurable_comp (conf_e s), lat_stationary .cylinder s⟩

theorem log_dil (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖ = Real.log ‖z‖ + s := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
    Real.log_mul (Real.exp_pos s).ne' (norm_ne_zero_iff.2 hz), Real.log_exp, add_comm]

theorem seen_fl (γ s : ℝ) {X : C(ℝ, ℝ)} (hX : GoodPath X) (Y : PlaneField) :
    seen γ s (fl γ (X, Y)) = fl γ (shiftC s X, lat s Y) := by
  rw [fl_eq γ hX, fl_eq γ (good_shift hX s)]
  refine MoT.S04C1.chg_rad (conf_e s) hX (good_shift hX s) (fun z _ hz => ?_) Y
  change X (Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖) -
    Q γ * Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖ + _ =
    X (Real.log ‖z‖ + s) - Q γ * Real.log ‖z‖
  rw [log_dil s hz, MoT.S24N8A.corr_dil]
  ring

/-- Sphere fields of any positive radial drift, in terms of the disk radial path. -/
theorem sphere_lint (γ : ℝ) {a : ℝ} (ha : 0 < a)
    {F : PlaneField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂MoT.S04C1.beadLaw γ 1 a Lt =
      ∫⁻ q, ∫⁻ Y, F (fl γ (scalePath (MoT.S24N8A.pth (√2 * a) q), Y))
        ∂Lt ∂excM 2 (√2 * a) := by
  let f : (TwoSided × ℝ) × PlaneField → PlaneField :=
    fun q => fl γ (scalePath (MoT.S24N8A.pth (√2 * a) q.1), q.2)
  have mf : Measurable f := (measurable_fl γ).comp
    ((measurable_scalePath.comp ((MoT.S24N8A.measurable_pth _).comp measurable_fst)).prodMk measurable_snd)
  let T : (TwoSided × ℝ) × PlaneField → (TwoSided × PlaneField) × ℝ :=
    fun q => ((q.1.1, q.2), q.1.2 / √2)
  have hT : MeasurePreserving T ((excM 2 (√2 * a)).prod Lt)
      ((twoSided.prod Lt).prod (maxInt 1 a)) :=
    (mp_rearr twoSided (maxInt 1 a) Lt).comp
      ((mp_exc_scale a).prod (MeasurePreserving.id Lt))
  have hb := MoT.S04C1.aem_bead (γ := γ) (v := 1) zero_le_one a Lt
  have he : (fun q => beadOf γ a 1 (T q)) =ᵐ[(excM 2 (√2 * a)).prod Lt] f := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_scaled_pth ha),
      Measure.quasiMeasurePreserving_fst.ae (ae_good_pth (mul_pos sqrt_two_pos ha))]
      with q hq hg
    dsimp [f, T, beadOf]
    rw [fl_eq γ (good_scale hg)]
    exact congrArg (fun X => radField γ X q.2) hq.symm
  have hm : MoT.S04C1.beadLaw γ 1 a Lt = ((excM 2 (√2 * a)).prod Lt).map f := by
    unfold MoT.S04C1.beadLaw
    rw [← hT.map_eq]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hT.map_eq]; exact hb)
      hT.measurable.aemeasurable]
    exact Measure.map_congr he
  rw [hm, lintegral_map hF mf]
  exact lintegral_prod _ (hF.comp mf).aemeasurable

theorem mean_seen_fl (γ s : ℝ) {X : C(ℝ, ℝ)} (hX : GoodPath X)
    {F : PlaneField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Y, F (seen γ s (fl γ (X, Y))) ∂Lt =
      ∫⁻ Y, F (fl γ (shiftC s X, Y)) ∂Lt := by
  simp only [seen_fl γ s hX]
  exact (mp_lat s).lintegral_comp
    (hF.comp ((measurable_fl γ).comp measurable_prodMk_left))

theorem mean_all_seen (γ : ℝ) {X : C(ℝ, ℝ)} (hX : GoodPath X)
    {F : PlaneField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Y, (∫⁻ s : ℝ, F (seen γ s (fl γ (X, Y)))) ∂Lt =
      ∫⁻ s : ℝ, ∫⁻ Y, F (fl γ (shiftC s X, Y)) ∂Lt := by
  have m : Measurable fun p : PlaneField × ℝ => F (seen γ p.2 (fl γ (X, p.1))) :=
    hF.comp ((measurable_seen γ).comp
      (((measurable_fl γ).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  rw [lintegral_lintegral_swap m.aemeasurable]
  exact lintegral_congr fun s => mean_seen_fl γ s hX hF

/-- Integrating dilations converts the sphere radial law into its occupation measure. -/
theorem sphere_shift (γ : ℝ) {a : ℝ} (ha : 0 < a)
    {F : PlaneField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, (∫⁻ s : ℝ, F (seen γ s h)) ∂MoT.S04C1.beadLaw γ 1 a Lt =
      ∫⁻ X, ∫⁻ Y, F (fl γ (scalePath X, Y)) ∂Lt ∂liftLaw (√2 * a) := by
  have m1 : Measurable fun q : PlaneField × ℝ => F (seen γ q.2 q.1) :=
    hF.comp (measurable_seen γ)
  have m2 : Measurable fun p : C(ℝ, ℝ) × PlaneField => F (fl γ (scalePath p.1, p.2)) :=
    hF.comp ((measurable_fl γ).comp
      ((measurable_scalePath.comp measurable_fst).prodMk measurable_snd))
  have m3 : Measurable fun X => ∫⁻ Y, F (fl γ (scalePath X, Y)) ∂Lt :=
    m2.lintegral_prod_right'
  rw [sphere_lint γ ha m1.lintegral_prod_right']
  rw [← MoT.S24N8A.nu_eq (mul_pos sqrt_two_pos ha), MoT.S24N8A.nu_lint _ m3]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_good_pth (mul_pos sqrt_two_pos ha)] with q hq
  exact mean_all_seen γ (good_scale hq) hF

end CriticalFK.P63
