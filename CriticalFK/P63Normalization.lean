import CriticalFK.P63LiftRoot

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63
open MoT MoT.Anc MoT.Pf.S24_N7

theorem bandMass_pos : 0 < bandMass := by
  have hm : Measurable fun x : ℂ => ENNReal.ofReal (Real.exp (-2 * Real.log ‖x‖)) := by fun_prop
  have hs : Function.support (fun x : ℂ => ENNReal.ofReal (Real.exp (-2 * Real.log ‖x‖))) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  unfold bandMass
  rw [setLIntegral_pos_iff hm, hs, univ_inter]
  let B : Set ℂ := {x | 1 < ‖x‖ ∧ ‖x‖ < Real.exp 1}
  have ho : IsOpen B := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hn : B.Nonempty := by
    refine ⟨(Real.exp (1/2) : ℝ), ?_⟩
    change 1 < ‖((Real.exp (1/2) : ℝ) : ℂ)‖ ∧ ‖((Real.exp (1/2) : ℝ) : ℂ)‖ < Real.exp 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨Real.one_lt_exp_iff.2 (by norm_num), Real.exp_lt_exp.2 (by norm_num)⟩
  exact (ho.measure_pos volume hn).trans_le (measure_mono fun x hx => ⟨hx.1.le, hx.2⟩)

theorem bandMass_lt_top : bandMass < ⊤ := by
  have hb : band ⊆ Metric.closedBall (0 : ℂ) (Real.exp 1) := fun x hx => by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2.le
  have hfin : volume band < ⊤ := (measure_mono hb).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hle : bandMass ≤ ∫⁻ _x in band, (1 : ℝ≥0∞) := by
    apply setLIntegral_mono' measurableSet_band
    intro x hx
    apply ENNReal.ofReal_le_one.2
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_nonneg hx.1))
  have hle' : bandMass ≤ volume band := by
    simpa only [lintegral_one, Measure.restrict_apply_univ] using hle
  exact hle'.trans_lt hfin

theorem tag_regular {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (u : ℝ) (G : PlaneField) :
    G + regular ⊤ (fun z => mean γ (coneDrift γ (4 - γ ^ 2)) u z + ins γ 1 z) =
      S33.tagField γ G u := by
  have he : regular ⊤ (S33.tagMean γ) =
      regular ⊤ (fun z => mean γ (coneDrift γ (4 - γ ^ 2)) 0 z + ins γ 1 z) := by
    apply reg_congr_ae
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    rw [ins_formula, norm_one, Real.posLog_one, add_zero]
    change S33.tagMean γ z = 0 - _ - _ + _
    rw [zero_sub]
    simpa only [neg_mul] using (tagMean_identity hγ hz).symm
  have hm : LocallyIntegrableOn
      (fun z => mean γ (coneDrift γ (4 - γ ^ 2)) 0 z + ins γ 1 z) (points (⊤ : Window)) :=
    ((locInt_mean γ _ 0).add (locInt_ins γ 1)).locallyIntegrableOn _
  unfold S33.tagField shift
  rw [he, add_assoc, ← MoT.S03S2.reg_add hm ((locallyIntegrable_const u).locallyIntegrableOn _)]
  congr 2
  funext z
  unfold mean
  ring

theorem root_one {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (u : ℝ)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (root γ (coneDrift γ (4 - γ ^ 2)) u 1 p, 1) ∂muW.prod Lt =
      ∫⁻ G, F (S33.tagField γ G (u / √2), 1) ∂fr := by
  let a := coneDrift γ (4 - γ ^ 2)
  have hΦ : Measurable fun G : PlaneField =>
      F (G + regular ⊤ (fun z => mean γ a (u / √2) z + ins γ 1 z), 1) :=
    hF.comp ((Lib.N25_2.measurable_add_fld _).prodMk measurable_const)
  calc
    _ = ∫⁻ p, F (frl p + regular ⊤ (fun z => mean γ a (u / √2) z + ins γ 1 z), 1) ∂muW.prod Lt := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_good_muW] with p hp
      exact congrArg (fun Z => F (Z, 1)) (root_frl γ a u 1 hp p.2).symm
    _ = ∫⁻ G, F (G + regular ⊤ (fun z => mean γ a (u / √2) z + ins γ 1 z), 1) ∂fr := (law_frl hΦ).symm
    _ = _ := lintegral_congr fun G => congrArg (fun Z => F (Z, 1)) (tag_regular hγ (u / √2) G)

theorem measurable_tagField (γ : ℝ) : Measurable fun p : ℝ × PlaneField => S33.tagField γ p.2 p.1 := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [S33.tagField, MoT.S03F1.shift_eval, MoT.S03S2.add_app]
  exact (((MoT.S03F1.measurable_eval φ).comp measurable_snd).add_const _).add (measurable_fst.mul_const _)

theorem right_final {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    right γ (coneDrift γ (4 - γ ^ 2)) 1 F =
      ENNReal.ofReal (√2) * ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((2 * γ - 4 / γ) * u)) *
        ∫⁻ G, F (S33.tagField γ G u, 1) ∂fr := by
  haveI : IsProbabilityMeasure fr := gauss_fr.1
  have hm : Measurable fun u : ℝ =>
      ENNReal.ofReal (Real.exp ((2 * γ - 4 / γ) * u)) * ∫⁻ G, F (S33.tagField γ G u, 1) ∂fr := by
    exact (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((2 * γ - 4 / γ) * u))).mul
      ((hF.comp ((measurable_tagField γ).prodMk measurable_const)).lintegral_prod_right')
  rw [← lintegral_div_sqrt_two hm]
  unfold right
  simp only [root_one hγ _ hF]
  apply lintegral_congr
  intro u
  congr 3
  rw [← density_exponent hγ]
  field_simp [sqrt_two_pos.ne']
  rw [sqrt_two_sq]
  ring

end CriticalFK.P63
