import CriticalFK.P786Syn
import CriticalFK.P603Disk
import MoT.S04B2I

/-! P786, part 2: restriction, dilation and folding of an angular series, sample by sample. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P786
open MoT.S03F1 MoT.S03F3 P605 S49

theorem cf_eq {U : Window} (φ : Test U) (i : ModeIndex) (X : C(ℝ, ℝ)) :
    cf (fun i : ModeIndex => i) φ i X = ∫ z, X (Real.log ‖z‖) * ang i z.arg * φ z := by
  simp only [cf, mul_assoc]

/-- The field is determined by the values of the coefficients on the window. -/
theorem Rep.unique {U : Window} {a b : Fam} {h k : Fld U} (H : Rep a h) (K : Rep b k)
    (e : ∀ i, ∀ z ∈ points U, a i (Real.log ‖z‖) = b i (Real.log ‖z‖)) : h = k := by
  refine DFunLike.ext _ _ fun φ => (H φ).unique ((K φ).congr_fun fun i => ?_)
  rw [cf_eq, cf_eq]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points U
  · simp only [e i z hz]
  · simp only [test_off φ hz, mul_zero]

theorem Rep.restrict {U V : Window} (hVU : V ≤ U) {a : Fam} {h : Fld U} (H : Rep a h) : Rep a (restrictField V h) := by
  intro φ
  rw [restrict_eval hVU]
  refine (H _).congr_fun fun i => ?_
  simp only [cf, asTest_apply hVU]

/-- Dilation shifts the time. -/
theorem Rep.dil {U V : Window} {s : ℝ} (hf : Conf (fun z => (Real.exp (-s) : ℂ) * z) V U) (h0 : ∀ z ∈ points V, z ≠ 0)
    {a b : Fam} {h : Fld U} (H : Rep a h) (e : ∀ i x, b i x = a i (x - s)) :
    Rep b (chg 0 V (fun z => (Real.exp (-s) : ℂ) * z) h) := by
  intro φ
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  rw [← S04B2.comp_eq_chg, S03F1.comp, hψ.apply hf.diff hf.inj hf.maps continuousOn_const]
  simp only [zero_mul, integral_zero, add_zero]
  refine (H ψ).congr_fun fun i => ?_
  rw [cf_eq, cf_eq, hψ.integral hf.diff hf.inj hf.maps fun z => a i (Real.log ‖z‖) * ang i z.arg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points V
  · have n0 := norm_ne_zero_iff.2 (h0 z hz)
    have e1 : Real.log ‖(Real.exp (-s) : ℂ) * z‖ = Real.log ‖z‖ - s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' n0, Real.log_exp]; ring
    simp only [e1, Complex.arg_real_mul z (Real.exp_pos (-s)), e]
  · simp only [test_off φ hz, mul_zero]

theorem arg_star_inv {z : ℂ} (hz : z ≠ 0) : (star z⁻¹).arg = z.arg := by
  have hn : 0 < (Complex.normSq z)⁻¹ := inv_pos.2 (Complex.normSq_pos.2 hz)
  have : star z⁻¹ = (((Complex.normSq z)⁻¹ : ℝ) : ℂ) * z := by
    rw [Complex.inv_def, star_mul', mul_comm]
    simp
  rw [this, Complex.arg_real_mul z hn]

/-- **Folding.** -/
theorem Rep.fold {a : Fam} {Y : PlaneField} (H : Rep a Y) : Rep (fun i => foldMode (a i)) (P603.foldP Y) := by
  intro φ
  have hc := P603.conf_inv
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  set φ₂ := asTest (⊤ : Window) fun z => ψ (star z) with h2
  have e2 : ∀ z, φ₂ z = ψ (star z) := exists_flip P603.star_top le_rfl ψ
  have a1 : S03F1.comp pWin (fun u => u⁻¹) (conjFld ⊤ Y) φ = Y φ₂ := by
    unfold S03F1.comp
    rw [hψ.apply hc.diff hc.inj hc.maps continuousOn_const, conjFld_eval P603.star_top le_rfl]
    simp [h2]
  have ev : P603.foldP Y φ = (√2)⁻¹ * (restrictField pWin Y φ + Y φ₂) := by rw [← a1]; rfl
  rw [ev]
  refine (((H.restrict le_top φ).add (H φ₂)).mul_left (√2)⁻¹).congr_fun fun i => ?_
  have p2 : cf (fun i : ModeIndex => i) φ₂ i (a i) = ∫ z, a i (-Real.log ‖z‖) * ang i z.arg * φ z := by
    rw [cf_eq, ← integral_star]
    simp only [e2, star_star]
    rw [hψ.integral hc.diff hc.inj hc.maps fun z => a i (Real.log ‖star z‖) * ang i (star z).arg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points pWin
    · simp only [arg_star_inv (P603.p_ne hz), norm_star, norm_inv, Real.log_inv]
    · simp only [test_off φ hz, mul_zero]
  have I : ∀ X : C(ℝ, ℝ), Integrable fun z => X (Real.log ‖z‖) * ang i z.arg * φ z := fun X => by
    have h1 : Integrable fun z => X (Real.log ‖z‖) * φ z := by
      refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · have hz' := P603.p_ne (φ.tsupport_subset hz)
        exact (X.continuous.continuousAt.comp ((continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz'))).mul φ.continuous.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    refine (h1.bdd_mul (c := 1) ((measurable_ang i).comp Complex.measurable_arg).aestronglyMeasurable
      (Eventually.of_forall fun z => abs_ang_le _ _)).congr (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply]; ring
  have I' : Integrable fun z => a i (-Real.log ‖z‖) * ang i z.arg * φ z := I ((a i).comp ⟨fun x => -x, by fun_prop⟩)
  have p1 := cf_eq φ i (a i)
  rw [p2, p1, cf_eq, ← integral_add (I (a i)) I', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (a i (Real.log ‖z‖) + a i (-Real.log ‖z‖)) / √2 * ang i z.arg * φ z =
    (√2)⁻¹ * (a i (Real.log ‖z‖) * ang i z.arg * φ z + a i (-Real.log ‖z‖) * ang i z.arg * φ z)
  ring

end CriticalFK.P786
