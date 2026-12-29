import CriticalFK.P564Cylinder
import Mathlib.Probability.ConditionalProbability

/-! Averages over a countable key, and covariances which vanish on finite cylinders. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal
namespace CriticalFK.P564

/-- An average is the average of the conditional averages given a countable key. -/
theorem integral_given_key {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] {μ : Measure Z} [IsFiniteMeasure μ] {key : Z → A}
    (hkey : Measurable key) {f : Z → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hb : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂μ = ∫ z, (∫ w, f w ∂μ[|{w | key w = key z}]) ∂μ := by
  let S : A → Set Z := fun a => {w | key w = a}
  let g : A → ℝ := fun a => ∫ w, f w ∂μ[|S a]
  have hS : ∀ a, MeasurableSet (S a) := fun a => hkey (measurableSet_singleton a)
  have hd : Pairwise (Function.onFun Disjoint S) := fun a b hab =>
    Set.disjoint_left.2 fun z ha hb => hab (ha.symm.trans hb)
  have hU : ⋃ a, S a = univ := eq_univ_of_forall fun z => mem_iUnion.2 ⟨key z, rfl⟩
  have hgb : ∀ a, |g a| ≤ |C| := by
    intro a
    have h0 : ∀ z, ‖f z‖ ≤ |C| := fun z => (hb z).trans (le_abs_self C)
    refine (norm_integral_le_of_norm_le_const (.of_forall h0)).trans ?_
    have h1 : (μ[|S a]).real univ ≤ 1 := by
      by_cases ha : μ (S a) = 0
      · simp [cond_eq_zero_of_meas_eq_zero ha]
      · have := cond_isProbabilityMeasure ha
        simp
    calc |C| * (μ[|S a]).real univ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _
  have hfi : Integrable f μ := Integrable.of_bound hf C (.of_forall hb)
  have hgi : Integrable (fun z => g (key z)) μ := Integrable.of_bound
    ((measurable_of_countable g).comp hkey).aestronglyMeasurable |C| (.of_forall fun z => hgb _)
  have e1 := hasSum_integral_iUnion hS hd (hfi.integrableOn (s := ⋃ a, S a))
  have e2 := hasSum_integral_iUnion hS hd (hgi.integrableOn (s := ⋃ a, S a))
  rw [hU, setIntegral_univ] at e1 e2
  refine e1.unique ?_
  convert e2 using 1
  funext a
  have h3 : ∫ z in S a, g (key z) ∂μ = ∫ z in S a, g a ∂μ :=
    setIntegral_congr_fun (hS a) fun z hz => congrArg g hz
  rw [h3, setIntegral_const]
  change _ = μ.real (S a) • ∫ w, f w ∂μ[|S a]
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_smul]
  by_cases ha : μ (S a) = 0
  · rw [Measure.restrict_eq_zero.2 ha]
    simp
  · have : μ.real (S a) * ((μ (S a))⁻¹).toReal = 1 := by
      rw [ENNReal.toReal_inv]
      exact mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨ha, measure_ne_top _ _⟩)
    rw [this, one_smul]

variable {Z X E ι : Type*} [MeasurableSpace Z]
  [TopologicalSpace X] [MeasurableSpace X] [PseudoMetrizableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [TopologicalSpace E] [MeasurableSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E]
  [BorelSpace E] [Countable ι]

omit [SecondCountableTopology X] in
/-- If a bounded weight is asymptotically uncorrelated with all finite readings of a
converging sequence of laws, then it is so with all bounded continuous readings. -/
theorem cov_of_cylinders {μ : ℕ → Measure Z} (hμ : ∀ j, IsProbabilityMeasure (μ j))
    {r : ℕ → Z → X × (ι → E)} (hr : ∀ j, Measurable (r j))
    {φ : ℕ → Z → ℝ} (hφ : ∀ j, Measurable (φ j)) {C : ℝ} (hC : ∀ j z, |φ j z| ≤ C)
    {ρ : Measure (X × (ι → E))} (hρ : IsProbabilityMeasure ρ)
    (hlim : ∀ f : (X × (ι → E)) →ᵇ ℝ, Tendsto (fun j => ∫ z, f (r j z) ∂μ j) atTop (𝓝 (∫ e, f e ∂ρ)))
    (hcyl : ∀ (I : Finset ι) (f : (X × (I → E)) →ᵇ ℝ), Tendsto (fun j =>
      ∫ z, φ j z * f (cut I (r j z)) ∂μ j - (∫ z, φ j z ∂μ j) * ∫ z, f (cut I (r j z)) ∂μ j)
        atTop (𝓝 0)) (f : (X × (ι → E)) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, φ j z * f (r j z) ∂μ j - (∫ z, φ j z ∂μ j) * ∫ z, f (r j z) ∂μ j)
      atTop (𝓝 0) := by
  let w : ℕ → Z → ℝ := fun j z => C + 1 + φ j z
  let m : ℕ → ℝ := fun j => ∫ z, w j z ∂μ j
  have hw1 : ∀ j z, 1 ≤ w j z := fun j z => by
    have := (abs_le.1 (hC j z)).1
    simp only [w]; linarith
  have hw2 : ∀ j z, w j z ≤ 2 * C + 1 := fun j z => by
    have := (abs_le.1 (hC j z)).2
    simp only [w]; linarith
  have hwm : ∀ j, Measurable (w j) := fun j => (hφ j).const_add _
  have hφi : ∀ j, Integrable (φ j) (μ j) := fun j =>
    Integrable.of_bound (hφ j).aestronglyMeasurable C (.of_forall (hC j))
  have hwi : ∀ j, Integrable (w j) (μ j) := fun j => (integrable_const _).add (hφi j)
  have hm1 : ∀ j, 1 ≤ m j := fun j => by
    have := integral_mono (integrable_const (1:ℝ)) (hwi j) (hw1 j)
    simpa using this
  have hm2 : ∀ j, m j ≤ 2 * C + 1 := fun j => by
    have := integral_mono (hwi j) (integrable_const (2 * C + 1)) (hw2 j)
    simpa using this
  let ν' : ℕ → Measure Z := fun j => (μ j).withDensity fun z => ENNReal.ofReal (w j z / m j)
  have hpos : ∀ j z, 0 ≤ w j z / m j := fun j z =>
    div_nonneg (zero_le_one.trans (hw1 j z)) (zero_le_one.trans (hm1 j))
  have hν' : ∀ j, IsProbabilityMeasure (ν' j) := fun j => ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((hwi j).div_const _) (.of_forall (hpos j)),
      integral_div, div_self (by have := hm1 j; positivity), ENNReal.ofReal_one]⟩
  -- the tilted averages
  have key : ∀ j (u : Z → ℝ), Measurable u → (∃ B, ∀ z, |u z| ≤ B) → ∫ z, u z ∂ν' j =
      (∫ z, φ j z * u z ∂μ j - (∫ z, φ j z ∂μ j) * ∫ z, u z ∂μ j) / m j + ∫ z, u z ∂μ j := by
    rintro j u hu ⟨B, hB⟩
    have hui : Integrable u (μ j) := Integrable.of_bound hu.aestronglyMeasurable B (.of_forall hB)
    have hpi : Integrable (fun z => φ j z * u z) (μ j) :=
      hui.bdd_mul (hφ j).aestronglyMeasurable (.of_forall (hC j))
    have hm0 : m j ≠ 0 := by have := hm1 j; positivity
    have hmval : m j = C + 1 + ∫ z, φ j z ∂μ j := by
      simp only [m, w]
      rw [integral_add (integrable_const _) (hφi j)]
      simp
    have e1 : ∫ z, u z ∂ν' j = ∫ z, (w j z / m j) * u z ∂μ j := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (((hwm j).div_const _).ennreal_ofReal) (.of_forall fun z => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [ENNReal.toReal_ofReal (hpos j z), smul_eq_mul]
    have e2 : ∫ z, (w j z / m j) * u z ∂μ j =
        ((C + 1) * ∫ z, u z ∂μ j + ∫ z, φ j z * u z ∂μ j) / m j := by
      rw [← integral_const_mul, ← integral_add (hui.const_mul _) hpi, ← integral_div]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [w]; ring
    rw [e1, e2, div_add' _ _ _ hm0]
    congr 1
    rw [hmval]; ring
  have hbd : ∀ {Y : Type _} [TopologicalSpace Y] (g : Y →ᵇ ℝ) (y : Y), |g y| ≤ ‖g‖ :=
    fun g y => g.norm_coe_le_norm y
  have hsmall : ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) → Tendsto (fun j => d j / m j) atTop (𝓝 0) := by
    intro d hd
    refine squeeze_zero_norm (fun j => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hd)
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ((hm1 j).trans (le_abs_self _))
  -- the tilted laws converge to the same limit
  have hconv : ∀ g : (X × (ι → E)) →ᵇ ℝ, Tendsto (fun j => ∫ z, g (r j z) ∂ν' j) atTop
      (𝓝 (∫ e, g e ∂ρ)) := by
    intro g
    have e : ∀ (j) (u : (X × (ι → E)) → ℝ), Measurable u →
        ∫ e, u e ∂(ν' j).map (r j) = ∫ z, u (r j z) ∂ν' j := fun j u hu =>
      integral_map (hr j).aemeasurable hu.aestronglyMeasurable
    have := weak_of_cylinders (μ := fun j => (ν' j).map (r j)) (ν := ρ)
      (fun j => ⟨by rw [Measure.map_apply (hr j) .univ, preimage_univ]; exact measure_univ⟩) hρ (fun I h => ?_) g
    · simpa only [e _ _ g.continuous.measurable] using this
    · have hh : Measurable fun e : X × (ι → E) => h (cut I e) :=
        h.continuous.measurable.comp (measurable_cut I)
      simp only [e _ _ hh]
      have h1 := hlim (h.compContinuous ⟨cut I, continuous_cut I⟩)
      have h2 := (hsmall _ (hcyl I h)).add h1
      rw [zero_add] at h2
      refine Tendsto.congr (fun j => ?_) h2
      exact (key j _ (hh.comp (hr j)) ⟨‖h‖, fun z => hbd h _⟩).symm
  have h1 := (hconv f).sub (hlim f)
  rw [sub_self] at h1
  have h2 : Tendsto (fun j => m j * ((∫ z, f (r j z) ∂ν' j) - ∫ z, f (r j z) ∂μ j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => (2 * C + 1) *
      ‖(∫ z, f (r j z) ∂ν' j) - ∫ z, f (r j z) ∂μ j‖) (fun j => ?_) ?_
    · rw [norm_mul]
      gcongr
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hm1 j))]
      exact hm2 j
    · simpa using (tendsto_zero_iff_norm_tendsto_zero.1 h1).const_mul (2 * C + 1)
  refine h2.congr fun j => ?_
  have hm0 : m j ≠ 0 := by have := hm1 j; positivity
  have hk := key j (fun z => f (r j z)) (f.continuous.measurable.comp (hr j))
    ⟨‖f‖, fun z => hbd f _⟩
  rw [hk, add_sub_cancel_right, mul_div_cancel₀ _ hm0]
end CriticalFK.P564
