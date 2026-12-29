import CriticalFK.P567Defs
import CriticalFK.P354Potential
import CriticalFK.P1450

/-! P567: the shift formula bounds the shift by a placed recipe on {pairing ≤ M}, with one constant for all shells. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P567
open I01

/-- (F + f, f) = (F, f) + E(f). -/
theorem pairing_shift {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (h : PlaneField) :
    pairing f (h + regular ⊤ f) = pairing f h + S16.shiftEnergy f := by
  let φ : Test ⊤ := ⟨f, hf, hc, fun _ _ => trivial⟩
  have e : S16.shiftEnergy f = ∫ z, f z * dirTest φ z := by
    have h1 := P354.energy φ
    refine h1.symm.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change f z * negLap φ z = f z * dirTest φ z
    rw [MoT.S03J1.dirTest_neg]
  change h (dirTest φ) + regular ⊤ f (dirTest φ) = h (dirTest φ) + _
  rw [Lib.N25_2.regular_apply (hf.continuous.locallyIntegrable.locallyIntegrableOn _), e]

/-- The Dirichlet energy does not see the place of the shell. -/
theorem energy_placed {r : S18.Recipe} (s : S15.Shell) (hs : 0 < s.radius) (hr : ContDiff ℝ (⊤ : ℕ∞) r.shift) :
    S16.shiftEnergy (r.placed s) = S16.shiftEnergy r.shift := by
  have hne : (s.radius : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd (z v : ℂ) : fderiv ℝ (r.placed s) z v = s.radius⁻¹ * fderiv ℝ r.shift ((z - s.center) / s.radius) v := by
    have h1 : HasFDerivAt (fun z : ℂ => (z - s.center) / s.radius) (s.radius⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := by
      have h2 := (((ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)).sub_const s.center).const_smul (s.radius⁻¹)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change (w - s.center) / s.radius = s.radius⁻¹ • (w - s.center)
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    have h3 : HasFDerivAt r.shift (fderiv ℝ r.shift ((z - s.center) / s.radius)) ((z - s.center) / s.radius) :=
      (hr.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h4 := (h3.comp z h1).fderiv
    change fderiv ℝ (r.shift ∘ fun z : ℂ => (z - s.center) / s.radius) z v = _
    rw [h4]
    simp
  unfold S16.shiftEnergy
  congr 1
  let G : ℂ → ℝ := fun w => (fderiv ℝ r.shift w 1)^2 + (fderiv ℝ r.shift w Complex.I)^2
  have e : (fun z : ℂ => (fderiv ℝ (r.placed s) z 1)^2 + (fderiv ℝ (r.placed s) z Complex.I)^2) =
      fun z => (s.radius⁻¹)^2 * G (s.radius⁻¹ • (z - s.center)) := by
    funext z
    have : (z - s.center) / s.radius = s.radius⁻¹ • (z - s.center) := by
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    rw [hd, hd, this]; simp only [G]; ring
  rw [e, integral_const_mul, integral_sub_right_eq_self (fun z => G (s.radius⁻¹ • z)) s.center,
    Measure.integral_comp_smul volume G]
  rw [Complex.finrank_real_complex, smul_eq_mul, abs_of_nonneg (by positivity)]
  field_simp
  rfl

theorem recipe_smooth {r : S18.Recipe} (h : RecipeOK r) : ContDiff ℝ (⊤ : ℕ∞) r.shift := h.1.sub (contDiff_const.mul h.2.1)

/-- In a mark-free shell a placed recipe has compact support off the marks. -/
theorem placed_support {r : S18.Recipe} (h : RecipeOK r) {c : S15.GridCode} (hc : Safe c) :
    HasCompactSupport (r.placed (actualShell c)) ∧ (0:ℂ) ∉ tsupport (r.placed (actualShell c)) ∧
      (1:ℂ) ∉ tsupport (r.placed (actualShell c)) := by
  have hr := P1450.radius_pos c
  have h1 : tsupport (r.placed (actualShell c)) ⊆ Metric.closedBall (actualShell c).center (2 * (actualShell c).radius) :=
    closure_minimal (fun z hz => by_contra fun hn => hz (P569.placed_zero h hr z hn)) Metric.isClosed_closedBall
  have h2 : Metric.closedBall (actualShell c).center (2 * (actualShell c).radius) ⊆
      Metric.closedBall (actualShell c).center (shellGeometry.enlargement * (actualShell c).radius) :=
    Metric.closedBall_subset_closedBall (by
      have : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
      rw [this]; nlinarith)
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h1, fun h0 => hc.2.1 (h2 (h1 h0)),
    fun h0 => hc.2.2 (h2 (h1 h0))⟩

theorem pairing_measurable (f : ℂ → ℝ) : Measurable (pairing f) := Lib.N25_2.measurable_eval _

theorem changed_measurable (f : ℂ → ℝ) : Measurable (S16.changedFields f) :=
  ((Lib.N25_2.measurable_add_fld _).comp measurable_fst).prodMk measurable_snd

/-- **Domination of the shift, uniform in the shell.** -/
theorem shift_le (hs : ShiftFormula) {r : S18.Recipe} (h : RecipeOK r) (M : ℝ) {c : S15.GridCode} (hc : Safe c)
    {S : Set FieldPair} (hSm : MeasurableSet S) (hS : ∀ F ∈ S, pairing (r.placed (actualShell c)) F.1 ≤ M)
    {J : FieldPair → ℝ≥0∞} (hJ : Measurable J) :
    ∫⁻ F in S, J (S16.changedFields (r.placed (actualShell c)) F) ∂refFields ≤
      ENNReal.ofReal (Real.exp (M + S16.shiftEnergy r.shift / 2)) * ∫⁻ F, J F ∂refFields := by
  set f := r.placed (actualShell c) with hf
  have h1 := P569.placed_smooth h (actualShell c)
  obtain ⟨h2, h3, h4⟩ := placed_support h hc
  have hE : S16.shiftEnergy f = S16.shiftEnergy r.shift := energy_placed _ (P1450.radius_pos c) (recipe_smooth h)
  set E := S16.shiftEnergy r.shift
  let B : Set FieldPair := {F | pairing f F.1 ≤ M + E}
  have hB : MeasurableSet B := measurableSet_le ((pairing_measurable f).comp measurable_fst) measurable_const
  have hm := changed_measurable f
  have hg : Measurable fun F : FieldPair => S16.gaussianLikelihood (S16.shiftEnergy f) (pairing f F.1) := by
    unfold S16.gaussianLikelihood
    have : Measurable fun F : FieldPair => pairing f F.1 := (pairing_measurable f).comp measurable_fst
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (this.sub_const _))
  calc ∫⁻ F in S, J (S16.changedFields f F) ∂refFields
      ≤ ∫⁻ F, B.indicator J (S16.changedFields f F) ∂refFields := by
        rw [← lintegral_indicator hSm]
        refine lintegral_mono fun F => ?_
        by_cases hF : F ∈ S
        · have : S16.changedFields f F ∈ B := by
            change pairing f (F.1 + regular ⊤ f) ≤ M + E
            rw [pairing_shift h1 h2, hE]; linarith [hS F hF]
          rw [indicator_of_mem hF, indicator_of_mem this]
        · rw [indicator_of_notMem hF]; exact zero_le
    _ = ∫⁻ F, S16.gaussianLikelihood (S16.shiftEnergy f) (pairing f F.1) * B.indicator J F ∂refFields := by
        rw [← lintegral_map (hJ.indicator hB) hm, hs f h1 h2 h3 h4,
          lintegral_withDensity_eq_lintegral_mul _ hg (hJ.indicator hB)]
        rfl
    _ ≤ ∫⁻ F, ENNReal.ofReal (Real.exp (M + E / 2)) * J F ∂refFields := by
        refine lintegral_mono fun F => ?_
        by_cases hF : F ∈ B
        · rw [indicator_of_mem hF]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
          have : pairing f F.1 ≤ M + E := hF
          rw [hE]; linarith
        · rw [indicator_of_notMem hF, mul_zero]; exact zero_le
    _ = _ := lintegral_const_mul _ hJ

end CriticalFK.P567
