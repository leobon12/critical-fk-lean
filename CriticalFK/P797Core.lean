import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! P797: classification of the homogeneous measures on the positive reals
(`P617.Gap8`). The measure weighted by `l ^ 4` and read in the coordinate
`log l` is invariant under translations, hence a multiple of Lebesgue measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P797

/-- The measure `l ^ 4 κ(dl)` in the coordinate `x = log l`. -/
def logM (κ : Measure ℝ) : Measure ℝ :=
  (κ.map Real.log).withDensity (fun x => ENNReal.ofReal (Real.exp (4 * x)))

theorem lintegral_logM (κ : Measure ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(logM κ) =
      ∫⁻ l, ENNReal.ofReal (Real.exp (4 * Real.log l)) * f (Real.log l) ∂κ := by
  have hw : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (4 * x))) := by fun_prop
  rw [logM, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_map (hw.mul hf) Real.measurable_log]
  rfl

theorem ae_pos {κ : Measure ℝ} (h0 : κ (Iic 0) = 0) : ∀ᵐ l ∂κ, 0 < l := by
  rw [ae_iff]
  simpa [Iic] using h0

theorem logM_invariant {κ : Measure ℝ} (h0 : κ (Iic 0) = 0)
    (hs : ∀ s : ℝ, 0 < s → κ.map (fun l => s * l) = ENNReal.ofReal (s ^ 4) • κ) :
    (logM κ).IsAddLeftInvariant := by
  refine ⟨fun t => ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable (fun l : ℝ =>
      ENNReal.ofReal (Real.exp (4 * Real.log l)) * f (Real.log l)) := by
    have := Real.measurable_log
    fun_prop
  have hmul : Measurable (fun l : ℝ => Real.exp t * l) := by fun_prop
  have key := congrArg (fun m : Measure ℝ => ∫⁻ l,
      ENNReal.ofReal (Real.exp (4 * Real.log l)) * f (Real.log l) ∂m)
      (hs (Real.exp t) (Real.exp_pos t))
  simp only [lintegral_map hm hmul, lintegral_smul_measure, smul_eq_mul] at key
  have h4 : (0 : ℝ) < Real.exp t ^ 4 := by positivity
  rw [lintegral_map hf (measurable_const_add t),
    lintegral_logM κ (f := fun x => f (t + x)) (hf.comp (measurable_const_add t)),
    lintegral_logM κ hf]
  have hne : ENNReal.ofReal (Real.exp t ^ 4) ≠ 0 := by simpa using h4
  refine (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).1 ?_
  rw [← key, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos h0] with l hl
  have hlog : Real.log (Real.exp t * l) = t + Real.log l := by
    rw [Real.log_mul (Real.exp_ne_zero t) hl.ne', Real.log_exp]
  simp only [hlog]
  rw [← mul_assoc, ← ENNReal.ofReal_mul h4.le]
  congr 3
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem logM_finite {κ : Measure ℝ} (h0 : κ (Iic 0) = 0)
    (hfin : ∀ a b : ℝ, 0 < a → κ (Icc a b) < ⊤) :
    IsFiniteMeasureOnCompacts (logM κ) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hsub : K ⊆ Icc a b := fun x hx => ⟨ha hx, hb hx⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [← lintegral_indicator_one measurableSet_Icc,
    lintegral_logM κ (measurable_one.indicator measurableSet_Icc)]
  have hle : ∫⁻ l, ENNReal.ofReal (Real.exp (4 * Real.log l)) *
        (Icc a b).indicator 1 (Real.log l) ∂κ ≤
      ∫⁻ l, (Icc (Real.exp a) (Real.exp b)).indicator
        (fun _ => ENNReal.ofReal (Real.exp (4 * b))) l ∂κ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pos h0] with l hl
    by_cases h : Real.log l ∈ Icc a b
    · have h' : l ∈ Icc (Real.exp a) (Real.exp b) :=
        ⟨(Real.le_log_iff_exp_le hl).1 h.1, (Real.log_le_iff_le_exp hl).1 h.2⟩
      rw [indicator_of_mem h, indicator_of_mem h', Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [h.2]))
    · rw [indicator_of_notMem h, mul_zero]
      exact zero_le
  refine hle.trans_lt ?_
  rw [lintegral_indicator_const measurableSet_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin _ _ (Real.exp_pos a))

/-- Substitution `l = exp x` on the positive half-line. -/
theorem lintegral_Ioi_exp (g : ℝ → ℝ≥0∞) :
    ∫⁻ l in Ioi (0 : ℝ), g l = ∫⁻ x, ENNReal.ofReal (Real.exp x) * g (Real.exp x) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  simpa only [abs_of_pos (Real.exp_pos _)] using h

/-- Going back from `logM κ` to `κ`. -/
theorem lintegral_eq_logM {κ : Measure ℝ} (h0 : κ (Iic 0) = 0)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ l, g l ∂κ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(4 * x))) * g (Real.exp x) ∂(logM κ) := by
  rw [lintegral_logM κ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos h0] with l hl
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul, Real.exp_log hl]

/-- A nonzero measure on the positive reals, finite on compact intervals and
homogeneous of degree `4`, is `C l ^ (-5) dl` with `C > 0`. -/
theorem classify {κ : Measure ℝ} (hne : κ ≠ 0) (h0 : κ (Iic 0) = 0)
    (hfin : ∀ a b : ℝ, 0 < a → κ (Icc a b) < ⊤)
    (hs : ∀ s : ℝ, 0 < s → κ.map (fun l => s * l) = ENNReal.ofReal (s ^ 4) • κ) :
    ∃ C : ℝ, 0 < C ∧ κ = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun l => ENNReal.ofReal (C * l ^ (-5 : ℝ))) := by
  have := logM_invariant h0 hs
  have := logM_finite h0 hfin
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, logM κ = c • (volume : Measure ℝ) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul (logM κ) volume⟩
  have hκ : κ = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun l => ENNReal.ofReal ((c : ℝ) * l ^ (-5 : ℝ))) := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hd : Measurable (fun l : ℝ => ENNReal.ofReal ((c : ℝ) * l ^ (-5 : ℝ))) := by
      fun_prop
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hg, lintegral_Ioi_exp,
      lintegral_eq_logM h0 hg, hc, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul c.coe_nonneg, ← ENNReal.ofReal_mul (Real.exp_pos x).le]
    congr 2
    rw [← Real.exp_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  refine ⟨c, ?_, hκ⟩
  rcases eq_or_ne c 0 with h | h
  · refine absurd ?_ hne
    rw [hκ, h]
    simp
  · exact_mod_cast pos_iff_ne_zero.2 h

end CriticalFK.P797
