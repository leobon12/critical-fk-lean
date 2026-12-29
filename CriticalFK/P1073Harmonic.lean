import IGBlueprint.Lib.N37_4FinTipHar

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real
namespace CriticalFK.P1073
open IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin LQGMetric
open LQGMetric.MarkovZB LQGMetric.MarkovHarm

/-- Gaussian domination forces the recorded means to annihilate local Laplacians.
The dominating law is the ambient law, without conditioning it on success. -/
theorem harmonic_kernel {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {U : Window} {Γ : Measure Ω} [IsProbabilityMeasure Γ]
    {h : Ω → Fld U} {M : Fld U} (hU : ZBAdmissible U)
    (hh : Measurable h) (hc : Gau U Γ h M) (hM : HarmonicDist M (points U))
    {μ : Measure X} [IsFiniteMeasure μ] {K : Kernel X (Fld U)} [IsMarkovKernel K]
    {A : X → Window} {g : X → Fld U} (hA : ∀ᵐ x ∂μ, A x ≤ U)
    (hG : ∀ᵐ x ∂μ, Gau (A x) (K x) id (g x))
    (hL : ∀ φ : Test U,
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (y φ)) ∂K x ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (h ω φ)) ∂Γ) :
    ∀ᵐ x ∂μ, HarmonicDist (g x) (points (A x)) := by
  have hM0 : ∀ ψ : Test U, M (lapT U ψ) = 0 := fun ψ => by
    obtain ⟨g, hg, hr⟩ := hM
    rw [lapT_eq, hr _ (cmTestOn (zsT ψ)).tsupport_subset]
    exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hg (zsTest (zsT ψ).2) ψ.tsupport_subset
  -- one direction and one bound
  have key : ∀ (σ : ℝ) (ψ : Test U) (n : ℕ), ∀ᵐ x ∂μ, ∃ s : ℕ,
      ∫⁻ y, ENNReal.ofReal (Real.exp (y (((s : ℝ) * σ) • lapT U ψ))) ∂K x <
        ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * greenCov (points U) (lapT U ψ) (lapT U ψ) / 2 + s / (n + 1))) := by
    intro σ ψ n
    set V := greenCov (points U) (lapT U ψ) (lapT U ψ) with hV
    set g : ℕ → X → ℝ≥0∞ := fun s x => ∫⁻ y, ENNReal.ofReal (Real.exp (y (((s : ℝ) * σ) • lapT U ψ))) ∂K x with hg
    have h1 : ∀ s : ℕ, (μ) {x | ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * V / 2 + s / (n + 1))) ≤ g s x} ≤
        ENNReal.ofReal (Real.exp (-(s / (n + 1)))) := fun s => by
      have hf : Measurable fun y : Fld U => ENNReal.ofReal (Real.exp (y (((s : ℝ) * σ) • lapT U ψ))) :=
        (Real.measurable_exp.comp (measurable_distOn_apply _)).ennreal_ofReal
      have h2 : AEMeasurable (g s) μ :=
        ((Measure.measurable_lintegral hf).comp K.measurable).aemeasurable
      have h4 : ∫⁻ x, g s x ∂μ ≤ ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * V / 2)) := by
        refine (hL _).trans ?_
        show ∫⁻ x, ENNReal.ofReal (Real.exp (h x (((s : ℝ) * σ) • lapT U ψ))) ∂Γ ≤ _
        rw [expo hU le_rfl hh hc, map_smul, hM0, smul_zero, zero_add]
        rw [show greenCov (points U) (((s : ℝ) * σ) • lapT U ψ : Test U) (((s : ℝ) * σ) • lapT U ψ : Test U) = ((s : ℝ) * σ) ^ 2 * V by
          rw [N26_1Fin.greenCov_smul_left hU le_rfl, N26_1Fin.greenCov_comm hU le_rfl, N26_1Fin.greenCov_smul_left hU le_rfl]; ring]
      have h5 := (meas_ge_le_lintegral_div h2 (ε := ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * V / 2 + s / (n + 1))))
        (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right h4 _)
      refine h5.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2; ring
    have h2 : Tendsto (fun s : ℕ => ENNReal.ofReal (Real.exp (-((s : ℝ) / (n + 1))))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' h2 fun s => (measure_mono fun x hx => ?_).trans (h1 s)) bot_le
    simp only [mem_ofPred_eq, not_exists, not_lt] at hx
    exact hx s
  have key' := ae_all_iff.2 fun q => ae_all_iff.2 fun n => (key 1 (lgen U q) n).and (key (-1) (lgen U q) n)
  filter_upwards [key', hA, hG] with x hx hax hM'
  let M' := g x
  refine harmonic_of_gen hax M' fun q hq => ?_
  have hb : ∀ (σ : ℝ) (n : ℕ), (∃ s : ℕ, ∫⁻ y, ENNReal.ofReal (Real.exp (y (((s : ℝ) * σ) • lapT U (lgen U q)))) ∂K x <
      ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * greenCov (points U) (lapT U (lgen U q)) (lapT U (lgen U q)) / 2 + s / (n + 1)))) →
      σ * M' (lapT U (lgen U q)) ≤ 1 / (n + 1) := by
    rintro σ n ⟨s, hs⟩
    change (∫⁻ y : Fld U, ENNReal.ofReal (Real.exp ((id y)
      (((s : ℝ) * σ) • lapT U (lgen U q)))) ∂K x) < _ at hs
    rw [expo hU hax measurable_id hM', map_smul, smul_eq_mul, N26_1Fin.greenCov_smul_left hU hax, N26_1Fin.greenCov_comm hU hax,
      N26_1Fin.greenCov_smul_left hU hax, green_lap hU hax _ hq, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at hs
    by_contra h6
    rw [not_le] at h6
    have h7 : (s : ℝ) * (1 / (n + 1)) ≤ s * (σ * M' (lapT U (lgen U q))) := mul_le_mul_of_nonneg_left h6.le (Nat.cast_nonneg s)
    rw [mul_one_div] at h7
    nlinarith
  have h8 : ∀ r : ℝ, (∀ n : ℕ, r ≤ 1 / ((n : ℝ) + 1)) → r ≤ 0 := fun r hr =>
    ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hr
  have h9 := h8 _ fun n => hb 1 n (hx q n).1
  have h10 := h8 _ fun n => hb (-1) n (hx q n).2
  linarith


end CriticalFK.P1073
