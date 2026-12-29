import PositiveQMetric.Field.ExponentBounds

/-! Exponential tails of the supremum of a centered Gaussian process with continuous paths on
a compact space (Fernique). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P94

/-- Any almost surely continuous centered Gaussian process on a compact space has an
exponentially small upper tail of its absolute supremum. The event is an outer event. -/
theorem gaussian_sup_tail {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [T2Space K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : K → Ω → ℝ} (hm : ∀ x, Measurable (X x))
    (hG : IsGaussianProcess X P) (h0 : ∀ x, ∫ ω, X x ω ∂P = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun x => X x ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      P {ω | ∃ x, u < |X x ω|} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  have hcN (ω : Ω) (h : ω ∉ N) : Continuous (fun x => X x ω) := by
    by_contra hn
    exact h (hN hn)
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  let F : Ω → C(K, ℝ) := fun ω =>
    if h : ω ∉ N then ⟨fun x => X x ω, hcN ω h⟩ else 0
  have hFe {ω : Ω} (h : ω ∉ N) (x : K) : F ω x = X x ω := by
    simp only [F, dite_eq_left h, ContinuousMap.coe_mk]
  have hFX (x : K) : (fun ω => F ω x) =ᵐ[P] X x := hNae.mono fun ω h => hFe h x
  have hF' : Measurable F := by
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    have he : (fun ω => F ω x) = Nᶜ.indicator (X x) := by
      funext ω
      by_cases h : ω ∈ N
      · have hn : ¬ω ∉ N := not_not.2 h
        simp only [F, dite_eq_right hn, ContinuousMap.zero_apply,
          indicator_of_notMem (notMem_compl_iff.2 h)]
      · rw [hFe h, indicator_of_mem (mem_compl h)]
    rw [he]
    exact (hm x).indicator hNm.compl
  have hF : AEMeasurable F P := hF'.aemeasurable
  let μ := P.map F
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  have hGμ : IsGaussianProcess (fun x : K => fun f : C(K, ℝ) => f x) μ := by
    constructor
    intro I
    have hm : Measurable (fun f : C(K, ℝ) => I.restrict (fun x => f x)) :=
      measurable_pi_iff.mpr fun i => (continuous_eval_const i.1).measurable
    refine ⟨hm.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hF]
    have he : ((fun f : C(K, ℝ) => I.restrict (fun x => f x)) ∘ F) =ᵐ[P]
        fun ω => I.restrict (X · ω) := by
      filter_upwards [hNae] with ω hω
      funext i
      simp only [Function.comp_apply, Finset.restrict, hFe hω]
    rw [Measure.map_congr he]
    exact (hG.hasGaussianLaw I).isGaussian_map
  have h0μ (x : K) : ∫ f : C(K, ℝ), f x ∂μ = 0 := by
    rw [integral_map hF (continuous_eval_const x).measurable.aestronglyMeasurable]
    exact (integral_congr_ae (hFX x)).trans (h0 x)
  obtain ⟨c, hcpos, hint⟩ := PositiveQMetric.compactGaussian_fernique μ hGμ h0μ
  have hi := hint.comp_aemeasurable hF
  let A := ∫ ω, Real.exp (c * ‖F ω‖ ^ 2) ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨Real.exp (1 / (4 * c)) * A, by positivity, fun u => ?_⟩
  have hquad (y : ℝ) : y ≤ 1 / (4 * c) + c * y ^ 2 := by
    have h : 1 / (4 * c) + c * y ^ 2 - y = (1 - 2 * c * y) ^ 2 / (4 * c) := by
      field_simp
      ring
    have h2 : 0 ≤ (1 - 2 * c * y) ^ 2 / (4 * c) := by positivity
    linarith
  have hsub : {ω | ∃ x, u < |X x ω|} ≤ᵐ[P]
      {ω | Real.exp (u - 1 / (4 * c)) ≤ Real.exp (c * ‖F ω‖ ^ 2)} := by
    filter_upwards [hNae] with ω hω
    rintro ⟨x, hx⟩
    have h1 : |X x ω| ≤ ‖F ω‖ := by
      have := (F ω).norm_coe_le_norm x
      simpa only [hFe hω, Real.norm_eq_abs] using this
    change Real.exp _ ≤ Real.exp _
    exact Real.exp_le_exp.2 (by linarith [hquad ‖F ω‖])
  refine (measure_mono_ae hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => (Real.exp_pos (c * ‖F ω‖ ^ 2)).le) hi
    (Real.exp (u - 1 / (4 * c)))
  have he : Real.exp (1 / (4 * c)) * A * Real.exp (-u) =
      A / Real.exp (u - 1 / (4 * c)) := by
    rw [eq_div_iff (Real.exp_pos _).ne', mul_right_comm, mul_right_comm, mul_assoc, mul_assoc,
      mul_comm A, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show 1 / (4 * c) + -u + (u - 1 / (4 * c)) = 0 by ring, Real.exp_zero, one_mul]
  rw [he, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hmk

/-- One centered Gaussian variable, uniformly in a variance bound. -/
theorem gaussian_exp_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hG : HasGaussianLaw X P)
    (h0 : ∫ ω, X ω ∂P = 0) {v : ℝ} (hv : Var[X; P] ≤ v) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * |X ω|)) P ∧
      ∫ ω, Real.exp (t * |X ω|) ∂P ≤ 2 * Real.exp (t ^ 2 * v / 2) := by
  have hX : AEMeasurable X P := hG.aemeasurable
  have hlaw : P.map X = gaussianReal 0 (Var[X; P]).toNNReal := by
    have := hG.map_eq_gaussianReal
    rwa [h0] at this
  have hexp (s : ℝ) : Integrable (fun ω => Real.exp (s * X ω)) P ∧
      ∫ ω, Real.exp (s * X ω) ∂P = Real.exp (s ^ 2 * Var[X; P] / 2) := by
    constructor
    · have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := (Var[X; P]).toNNReal) s
      rw [← hlaw] at hi
      exact hi.comp_aemeasurable hX
    · have hm := mgf_gaussianReal (X := X) (p := P) ⟨hX, hlaw⟩ s
      rw [mgf] at hm
      rw [hm, Real.coe_toNNReal _ (variance_nonneg _ _)]
      congr 1
      ring
  have hb (ω : Ω) : Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp (-t * X ω) := by
    rcases abs_cases (X ω) with h | h
    · rw [h.1]; linarith [Real.exp_pos (-t * X ω)]
    · rw [h.1, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * X ω)]
  have hi := (hexp t).1.add (hexp (-t)).1
  have hint : Integrable (fun ω => Real.exp (t * |X ω|)) P := by
    refine hi.mono' (hX.abs.const_mul t).exp.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hb ω
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ ω, (Real.exp (t * X ω) + Real.exp (-t * X ω)) ∂P := integral_mono hint hi hb
    _ = 2 * Real.exp (t ^ 2 * Var[X; P] / 2) := by
      rw [integral_add (hexp t).1 (hexp (-t)).1, (hexp t).2, (hexp (-t)).2, neg_sq]
      ring
    _ ≤ _ := by gcongr

end CriticalFK.P94
