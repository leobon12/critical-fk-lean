import CriticalFK.P107Past
import CriticalFK.P106Clauses
import CriticalFK.P100Transverse

/-! P107: the smoothed average of a field, and the step from the wedge back to the disk:
the likelihood of a smoothed average is at most the average of the likelihoods (Jensen), and each
of these turns the wedge lift into the disk lift on functions of the earlier field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal
namespace CriticalFK.P107
open CriticalFK.S05

/-- The average of a field against the kernel at the level `n`. -/
def smooth (n : ℕ) (h : S04.StripField) : ℝ := ∫ y, transverseAverage h y * tailKernel n y

theorem kernel_cont {v : ℝ} (hv : 0 < v) : Continuous (tailKernel v) := by
  rw [P106.kernel_eq hv]
  exact continuous_const.mul (P106.bump_cont.comp (by fun_prop))

theorem kernel_zero {y : ℝ} : tailKernel ((0 : ℕ) : ℝ) y = 0 := by simp [tailKernel]

theorem kernel_meas (n : ℕ) : Measurable (tailKernel n) := by
  rcases n.eq_zero_or_pos with rfl | h
  · rw [show tailKernel ((0 : ℕ) : ℝ) = fun _ => 0 from funext fun _ => kernel_zero]; exact measurable_const
  · exact (kernel_cont (Nat.cast_pos.2 h)).measurable

theorem measurable_smooth (n : ℕ) : Measurable (smooth n) := by
  have h : Measurable fun q : S04.StripField × ℝ => transverseAverage q.1 q.2 * tailKernel n q.2 :=
    P101.measurable_transverse.mul ((kernel_meas n).comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The average reads the field near the support of the kernel only. -/
theorem smooth_congr {n : ℕ} (hn : 0 < n) {h h' : S04.StripField}
    (e : restrictField (slab (n - 3 / n) (n - 1 / (2 * n))) h = restrictField (slab (n - 3 / n) (n - 1 / (2 * n))) h') :
    smooth n h = smooth n h' := by
  have hv : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold smooth
  congr 1
  funext y
  by_cases hy : y ∈ tsupport (tailKernel n)
  · have k := P106.kernel_support hv hy
    have k1 : (2 : ℝ) / n < 3 / n := by gcongr; norm_num
    have k2 : (1 : ℝ) / (2 * n) < 1 / n := by
      rw [div_lt_div_iff₀ (by positivity) hv]; linarith
    rw [average_congr (a := n - 3 / n) (b := n - 1 / (2 * n)) ⟨by linarith [k.1], by linarith [k.2]⟩ e]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]

/-! ### Jensen -/

def wt (γ x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-drift γ * x))

theorem measurable_wt (γ : ℝ) : Measurable (wt γ) := by unfold wt; fun_prop

theorem wt_smooth (γ : ℝ) {v : ℝ} (hv : 0 < v) (X : C(ℝ, ℝ)) :
    wt γ (∫ y, X y * tailKernel v y) ≤ ∫⁻ y, wt γ (X y) * ENNReal.ofReal (tailKernel v y) := by
  have kc := kernel_cont hv
  have kn := P106.kernel_nonneg hv
  have ks : HasCompactSupport (tailKernel v) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (P106.kernel_support hv)
  have mk : Measurable fun y => (tailKernel v y).toNNReal := kc.measurable.real_toNNReal
  have int : ∀ φ : ℝ → ℝ, Continuous φ → Integrable fun y => φ y * tailKernel v y := fun φ hφ =>
    (hφ.mul kc).integrable_of_hasCompactSupport ks.mul_left
  set μ : Measure ℝ := volume.withDensity fun y => ((tailKernel v y).toNNReal : ℝ≥0∞) with hμ
  have hc : ∀ y, ((tailKernel v y).toNNReal : ℝ) = tailKernel v y := fun y => Real.coe_toNNReal _ (kn y)
  have i1 : ∀ φ : ℝ → ℝ, ∫ y, φ y ∂μ = ∫ y, φ y * tailKernel v y := fun φ => by
    rw [hμ, integral_withDensity_eq_integral_smul mk]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, hc]; ring
  have i2 : ∀ φ : ℝ → ℝ, Continuous φ → Integrable φ μ := fun φ hφ => by
    rw [hμ, integrable_withDensity_iff_integrable_smul mk]
    refine (int φ hφ).congr (ae_of_all _ fun y => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, hc]; ring
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : ∫⁻ y, ENNReal.ofReal (tailKernel v y) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (by simpa using int (fun _ => 1) continuous_const) (ae_of_all _ kn),
        P106.kernel_mass hv, ENNReal.ofReal_one]
    exact h1⟩
  have hX : Continuous fun y => X y := X.continuous
  have hE : Continuous fun y => Real.exp (-drift γ * X y) := Real.continuous_exp.comp (continuous_const.mul hX)
  have J := (convexOn_exp).map_integral_le (μ := μ) (f := fun y => -drift γ * X y) Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => mem_univ _) (i2 _ (continuous_const.mul hX)) (i2 _ hE)
  rw [integral_const_mul, i1, i1] at J
  unfold wt
  refine (ENNReal.ofReal_le_ofReal J).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (int _ hE) (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (kn y))]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (Real.exp_pos _).le

theorem ae_transverseW (γ : ℝ) :
    ∀ᵐ l ∂sigmaW γ, ∀ u, transverseAverage (liftField l) u = l.1 u := by
  rw [P105.sigmaW_eq]
  have a : ∀ᵐ l ∂(P105.radW (S05.drift γ)).prod (gaussField hWin latH), P110.LatGood l.2 :=
    Measure.quasiMeasurePreserving_snd.ae P110.ae_latGood
  filter_upwards [a] with l hl u using P100.transverse_lift hl u

instance (γ : ℝ) : SFinite (sigmaW γ) := by rw [P105.sigmaW_eq]; infer_instance

/-- **From the wedge lift to the disk lift.** -/
theorem wedge_side {γ : ℝ} (hγ : Subcritical γ) {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : K ≤ n - 2 / n)
    {u : S04.StripField → ℝ≥0∞} (hu : Measurable[fieldPast K] u) :
    ∫⁻ l, u (liftField l) * wt γ (smooth n (liftField l)) ∂sigmaW γ ≤ ∫⁻ l, u (liftField l) ∂sigmaD γ := by
  have hv : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have mu : Measurable fun l => u (liftField l) := (hu.mono (fieldPast_le K) le_rfl).comp P105.meas_liftField
  have mX : Measurable fun q : Lift × ℝ => q.1.1 q.2 :=
    (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable.comp
      (measurable_fst.fst.prodMk measurable_snd)
  have mk : Measurable fun y => ENNReal.ofReal (tailKernel n y) := (kernel_meas n).ennreal_ofReal
  have mF : Measurable fun q : Lift × ℝ => u (liftField q.1) * (wt γ (q.1.1 q.2) * ENNReal.ofReal (tailKernel n q.2)) :=
    (mu.comp measurable_fst).mul (((measurable_wt γ).comp mX).mul (mk.comp measurable_snd))
  calc _ ≤ ∫⁻ l, (∫⁻ y, u (liftField l) * (wt γ (l.1 y) * ENNReal.ofReal (tailKernel n y))) ∂sigmaW γ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_transverseW γ] with l hl
        have m1 : Measurable fun y => wt γ (l.1 y) * ENNReal.ofReal (tailKernel n y) :=
          ((measurable_wt γ).comp l.1.continuous.measurable).mul mk
        rw [lintegral_const_mul _ m1]
        refine mul_le_mul_right ?_ _
        have e : smooth n (liftField l) = ∫ y, l.1 y * tailKernel n y := by unfold smooth; simp only [hl]
        rw [e]; exact wt_smooth γ hv l.1
    _ = ∫⁻ y, ∫⁻ l, u (liftField l) * (wt γ (l.1 y) * ENNReal.ofReal (tailKernel n y)) ∂sigmaW γ :=
        lintegral_lintegral_swap mF.aemeasurable
    _ = ∫⁻ y, (∫⁻ l, u (liftField l) ∂sigmaD γ) * ENNReal.ofReal (tailKernel n y) := by
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ tsupport (tailKernel n)
        · have k := (P106.kernel_support hv hy).1
          have m2 : Measurable fun l : Lift => u (liftField l) * wt γ (l.1 y) :=
            mu.mul ((measurable_wt γ).comp (mX.comp (measurable_id.prodMk measurable_const)))
          have L : ∫⁻ l, u (liftField l) ∂sigmaD γ = ∫⁻ l, u (liftField l) * wt γ (l.1 y) ∂sigmaW γ :=
            lintegral_likelihood hγ y (hu.comp (liftField_past (hK.trans k)))
          rw [L, ← lintegral_mul_const _ m2]
          exact lintegral_congr fun l => (mul_assoc _ _ _).symm
        · simp [image_eq_zero_of_notMem_tsupport hy]
    _ = ∫⁻ l, u (liftField l) ∂sigmaD γ := by
        have i : Integrable (tailKernel n) := (kernel_cont hv).integrable_of_hasCompactSupport
          (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (P106.kernel_support hv))
        rw [lintegral_const_mul _ mk, ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (P106.kernel_nonneg hv)),
          P106.kernel_mass hv, ENNReal.ofReal_one, mul_one]

end CriticalFK.P107
#print axioms CriticalFK.P107.wedge_side
