import CriticalFK.P1211Dense

/-! P1348, 5: a test which crosses the boundary of the window is the limit of tests in the window,
up to the recorded mean. The first proof is that of `P1211.exists_inner`, with the integrals over
smaller windows added. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin
namespace CriticalFK.P1348

theorem inner_mass {U : Window} {ρ : ℕ → ℂ → ℝ} (h1 : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n))
    (h3 : ∀ n z, 0 ≤ ρ n z ∧ ρ n z ≤ 1) (h4 : ∀ z ∈ points U, ∀ᶠ n in atTop, ρ n z = 1)
    (φ : PlaneTest) {V : Window} (hV : V ≤ U) :
    Tendsto (fun n => ∫ z in points V, ρ n z * φ z) atTop (𝓝 (∫ z in points V, φ z)) := by
  have hi : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine tendsto_integral_of_dominated_convergence (fun z => ‖φ z‖)
    (fun n => ((h1 n).continuous.mul φ.continuous).aestronglyMeasurable) hi.norm.integrableOn
    (fun n => ae_of_all _ fun z => ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (h3 n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h3 n z).2
  · refine (ae_restrict_iff' V.isOpen.measurableSet).2 (ae_of_all _ fun z hz => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h4 z (hV hz)] with n hn
    rw [hn, one_mul]

/-- Tests supported in the window which exhaust a plane test there. -/
theorem inner_tests {U : Window} (hU : Anch U) (hne : (U : Set ℂ).Nonempty) (φ : PlaneTest) :
    ∃ χ : ℕ → PlaneTest, (∀ n, tsupport (χ n) ⊆ points U) ∧
      Tendsto (fun n => greenCov (points U) (φ - χ n : PlaneTest) (φ - χ n : PlaneTest)) atTop (𝓝 0) ∧
      ∀ V : Window, V ≤ U → Tendsto (fun n => ∫ z in points V, χ n z) atTop (𝓝 (∫ z in points V, φ z)) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := N4_1Field.exists_cutoffs U
  let χ : ℕ → PlaneTest := fun n => ⟨fun z => ρ n z * φ z, (h1 n).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun _ _ => trivial⟩
  have hχ : ∀ n z, χ n z = ρ n z * φ z := fun _ _ => rfl
  refine ⟨χ, fun n => tsupport_mul_subset_left.trans (h2 n), ?_, fun V hV => inner_mass h1 h3 h4 φ hV⟩
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hCb⟩ := hU.local_bound R
  set B : Set ℂ := Metric.closedBall (0 : ℂ) R with hB
  have hBc : IsCompact B := isCompact_closedBall 0 R
  have hUm : MeasurableSet (U : Set ℂ) := U.isOpen.measurableSet
  have hφ0 : ∀ z ∉ B, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hR h)
  let D : ℕ → ℝ := fun n => ∫ z in B, ((U : Set ℂ).indicator (fun z => φ z - χ n z) z) ^ 2
  have hD : Tendsto D atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in B, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun n => ((((φ.continuous.sub (χ n).continuous).measurable.indicator hUm).pow_const
        2).aestronglyMeasurable))
      ((φ.continuous.pow 2).continuousOn.integrableOn_compact hBc) (fun n => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, abs_pow, ← sq_abs (φ z)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      by_cases hz : z ∈ (U : Set ℂ)
      · rw [indicator_of_mem hz, hχ, show φ z - ρ n z * φ z = (1 - ρ n z) * φ z by ring, abs_mul]
        have := h3 n z
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
    · by_cases hz : z ∈ (U : Set ℂ)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h4 z hz] with n hn
        rw [indicator_of_mem hz, hχ, hn]; ring
      · simp only [indicator_of_notMem hz]; simp
  have hle : ∀ n, greenCov (points U) (φ - χ n : PlaneTest) (φ - χ n : PlaneTest) ≤ C * D n := by
    intro n
    set d : PlaneTest := φ - χ n with hd
    have hdv : ∀ z, d z = φ z - χ n z := fun _ => rfl
    have hD0 : 0 ≤ D n := integral_nonneg fun _ => sq_nonneg _
    refine gc_le hU hne (mul_nonneg hC hD0) fun f => ?_
    have hfc : Continuous f.1 := f.2.1.continuous
    have e1 : ∫ z, f.1 z * d z =
        ∫ z in B, f.1 z * (U : Set ℂ).indicator (fun z => φ z - χ n z) z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
        (f := fun z => f.1 z * d z) fun z hz => by
          rw [hdv, hχ, hφ0 z hz]; ring]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (U : Set ℂ)
      · simp only [indicator_of_mem hz, hdv]
      · have : f.1 z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (f.2.2.2 h)
        simp only [this, zero_mul]
    have hbd : ∃ M : ℝ, ∀ z, ‖(U : Set ℂ).indicator (fun z => φ z - χ n z) z‖ ≤ M := by
      obtain ⟨M, hM⟩ := (φ - χ n : PlaneTest).hasCompactSupport.exists_bound_of_continuous
        (φ - χ n : PlaneTest).continuous
      refine ⟨M, fun z => ?_⟩
      by_cases hz : z ∈ (U : Set ℂ)
      · rw [indicator_of_mem hz]; exact hM z
      · rw [indicator_of_notMem hz, norm_zero]; exact (norm_nonneg _).trans (hM z)
    obtain ⟨M, hM⟩ := hbd
    have hmi : Measurable ((U : Set ℂ).indicator (fun z => φ z - χ n z)) :=
      (φ.continuous.sub (χ n).continuous).measurable.indicator hUm
    have hfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
    have i2 : IntegrableOn (fun z => (U : Set ℂ).indicator (fun z => φ z - χ n z) z ^ 2) B :=
      Measure.integrableOn_of_bounded (M := M ^ 2) hfin (hmi.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM z) 2)
    have i3 : IntegrableOn (fun z => f.1 z * (U : Set ℂ).indicator (fun z => φ z - χ n z) z) B := by
      exact Integrable.mul_bdd (c := M) (hfc.continuousOn.integrableOn_compact hBc)
        hmi.aestronglyMeasurable (ae_of_all _ hM)
    have h5 := LQGMetric.MarkovVer2.sq_integral_mul_le (μ := volume.restrict B)
      ((hfc.pow 2).continuousOn.integrableOn_compact hBc) i2 i3
    rw [e1]
    calc _ ≤ _ := h5
      _ ≤ (C * En U f.1) * D n := mul_le_mul_of_nonneg_right (hCb f.1 f.2) hD0
      _ = C * D n * En U f.1 := by ring
  exact squeeze_zero (fun n => P1210.green_nonneg hU _) hle (by simpa using hD.const_mul C)

/-- **Crossing tests.** Almost surely the field minus its mean, tested by the rest, is small. -/
theorem crossing {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} (hU : Anch U) (hne : (U : Set ℂ).Nonempty) {K : Ω → PlaneField}
    (hK : Measurable K) (m : PlaneField)
    (hc : ∀ φ : PlaneTest, ∫ ω, cis (K ω φ) ∂P =
      charGaussian (m φ) (greenCov (points U) φ φ)) (φ : PlaneTest) :
    ∃ χ : ℕ → PlaneTest, (∀ n, tsupport (χ n) ⊆ points U) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => K ω (φ - χ n) - m (φ - χ n)) atTop (𝓝 0)) ∧
      ∀ V : Window, V ≤ U → Tendsto (fun n => ∫ z in points V, χ n z) atTop
        (𝓝 (∫ z in points V, φ z)) := by
  obtain ⟨χ, h1, h2, h3⟩ := inner_tests hU hne φ
  have hKφ : ∀ ψ : PlaneTest, Measurable fun ω => K ω ψ := fun ψ =>
    (LQGMetric.measurable_distOn_apply ψ).comp hK
  have hsm : ∀ (t : ℝ) (ψ : PlaneTest), greenCov (points U) (t • ψ : PlaneTest) (t • ψ : PlaneTest) =
      t ^ 2 * greenCov (points U) ψ ψ := fun t ψ => by
    have e1 : greenCov (points U) (t • ψ : PlaneTest) (t • ψ : PlaneTest) = _ := gc_self hU _
    have e2 : greenCov (points U) ψ ψ = _ := gc_self hU ψ
    rw [e1, e2, rz_smul hU hne, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hlaw : ∀ ψ : PlaneTest, P.map (fun ω => K ω ψ - m ψ) =
      gaussianReal 0 (greenCov (points U) ψ ψ).toNNReal := by
    intro ψ
    have hm : Measurable fun ω => K ω ψ - m ψ := (hKφ ψ).sub_const _
    have : IsProbabilityMeasure (P.map fun ω => K ω ψ - m ψ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    have h3 := hc (t • ψ)
    rw [hsm] at h3
    have e : ∀ T : PlaneField, T (t • ψ) = t * T ψ := fun T => by rw [map_smul]; rfl
    simp only [e] at h3
    have e4 : ∀ ω, Complex.exp (t * ((K ω ψ - m ψ : ℝ) : ℂ) * Complex.I) =
        cis (t * K ω ψ) * cis (-(t * m ψ)) := fun ω => by
      rw [cis, cis, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e4]
    rw [integral_mul_const, h3, charGaussian, cis, ← Complex.exp_add]
    have h5 : ((greenCov (points U) ψ ψ).toNNReal : ℝ) = greenCov (points U) ψ ψ :=
      Real.coe_toNNReal _ (P1210.green_nonneg hU ψ)
    congr 1
    rw [show (((greenCov (points U) ψ ψ).toNNReal : NNReal) : ℂ) =
      ((greenCov (points U) ψ ψ : ℝ) : ℂ) by rw [← h5]; simp]
    push_cast; ring
  obtain ⟨ns, hm, hns⟩ := (N21_2.centered_gaussian_tendstoInMeasure (P := P)
    (fun n => ((hKφ (φ - χ n)).sub_const (m (φ - χ n))).aemeasurable)
    (fun n => P1210.green_nonneg hU _) (fun n => hlaw _) h2).exists_seq_tendsto_ae
  refine ⟨fun k => χ (ns k), fun k => h1 _, hns, fun V hV => (h3 V hV).comp hm.tendsto_atTop⟩

end CriticalFK.P1348
