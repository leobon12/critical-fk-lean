import CriticalFK.P1300Graph

/-! P1300, the model-independent half, part two: the limiting weight is the derivative of the
macro limits, and the clipped weights converge jointly with the macro coordinates. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1300

section Cut
variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [HasOuterApproxClosed M]

/-- Continuous cutoffs which vanish off an open set V and increase to its indicator. -/
theorem exists_cutoffs {V : Set M} (hV : IsOpen V) : ∃ χ : ℕ → M →ᵇ ℝ,
    (∀ n s, |χ n s| ≤ 1) ∧ (∀ n, ∀ s ∉ V, χ n s = 0) ∧
      ∀ s, Tendsto (fun n => χ n s) atTop (𝓝 (V.indicator 1 s)) := by
  let f := hV.isClosed_compl.apprSeq
  have hf1 : ∀ n s, f n s ≤ 1 := fun n s => HasOuterApproxClosed.apprSeq_apply_le_one hV.isClosed_compl n s
  have hc : ∀ n, Continuous fun s => 1 - ((f n s : ℝ≥0) : ℝ) := fun n =>
    continuous_const.sub (NNReal.continuous_coe.comp (f n).continuous)
  have hb : ∀ n s, |1 - ((f n s : ℝ≥0) : ℝ)| ≤ 1 := by
    intro n s
    have h1 : ((f n s : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hf1 n s
    rw [abs_of_nonneg (by linarith)]
    linarith [NNReal.coe_nonneg (f n s)]
  refine ⟨fun n => BoundedContinuousFunction.ofNormedAddCommGroup _ (hc n) 1 (hb n), hb, ?_, ?_⟩
  · intro n s hs
    have h1 : f n s = 1 := HasOuterApproxClosed.apprSeq_apply_eq_one hV.isClosed_compl n hs
    change 1 - ((f n s : ℝ≥0) : ℝ) = 0
    rw [h1]; simp
  · intro s
    have h1 := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hV.isClosed_compl) s
    have h2 := (NNReal.tendsto_coe.2 h1).const_sub 1
    refine (h2.congr fun n => rfl).trans (le_of_eq ?_)
    congr 1
    by_cases hs : s ∈ V <;> simp [hs]

theorem tendsto_cut {V : Set M} (hV : IsOpen V) {χ : ℕ → M →ᵇ ℝ} (hb : ∀ n s, |χ n s| ≤ 1)
    (hl : ∀ s, Tendsto (fun n => χ n s) atTop (𝓝 (V.indicator 1 s))) (μ : Measure M)
    [IsFiniteMeasure μ] (φ : M →ᵇ ℝ) :
    Tendsto (fun n => ∫ s, φ s * χ n s ∂μ) atTop (𝓝 (∫ s in V, φ s ∂μ)) := by
  rw [← integral_indicator hV.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
    (fun n => (φ.continuous.mul (χ n).continuous).measurable.aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun s => ?_) (.of_forall fun s => ?_)
  · rw [norm_mul]
    exact (mul_le_mul (φ.norm_coe_le_norm s) (hb n s) (abs_nonneg _) (norm_nonneg _)).trans
      (mul_one _).le
  · have := (hl s).const_mul (φ s)
    refine this.trans (le_of_eq ?_)
    congr 1
    by_cases hs : s ∈ V <;> simp [hs]

/-- Tests supported in V determine the two measures on V. -/
theorem restrict_eq {V : Set M} (hV : IsOpen V) {g : M → ℝ} (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s)
    {C : ℝ} (hC : ∀ s ∈ V, |g s| ≤ C) (A₀ R₀ : Measure M) [IsFiniteMeasure A₀] [IsFiniteMeasure R₀]
    (h : ∀ φ : M →ᵇ ℝ, (∀ s ∉ V, φ s = 0) → ∫ s, φ s ∂A₀ = ∫ s, φ s * g s ∂R₀) :
    A₀.restrict V = (R₀.withDensity fun s => ENNReal.ofReal (g s)).restrict V := by
  obtain ⟨χ, hb, h0, hl⟩ := exists_cutoffs hV
  let ν := (R₀.withDensity fun s => ENNReal.ofReal (g s)).restrict V
  have hν : ν = (R₀.restrict V).withDensity fun s => ENNReal.ofReal (g s) :=
    restrict_withDensity hV.measurableSet _
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν, withDensity_apply _ .univ, Measure.restrict_univ]
    refine (setLIntegral_mono (measurable_const (a := ENNReal.ofReal C)) fun s hs =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC s hs))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  change A₀.restrict V = ν
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  have h1 := tendsto_cut hV hb hl A₀ φ
  have h2 := tendsto_cut hV hb hl ν φ
  have h3 : ν.restrict V = ν := by
    simp only [ν, Measure.restrict_restrict hV.measurableSet, inter_self]
  rw [h3] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have e := h (φ * χ n) fun s hs => by simp [h0 n s hs]
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply] at e
  rw [e, hν,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by simp [h0 n s hs]]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [ENNReal.toReal_ofReal (hg0 s), smul_eq_mul]
  ring

end Cut

variable {E M : Type} [MeasurableSpace E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [HasOuterApproxClosed M] [SecondCountableTopology M]
  {A R : ℕ → Measure E} {π : E → M} {g : M → ℝ} {U : Set M} {A₀ R₀ : Measure M}

/-- Around each point of U: one open set on which g is bounded and the laws are close. -/
theorem good_nhd (hgc : ContinuousOn g U) (hU : IsOpen U)
    (hloc : ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ CloseOn A R π g V) {W : Set M} (hW : IsOpen W)
    {s : M} (hs : s ∈ U) (hsW : s ∈ W) : ∃ V, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∩ W ∧
      (∀ r ∈ V, |g r| ≤ |g s| + 1) ∧ CloseOn A R π g V := by
  obtain ⟨V, hV, hsV, hc⟩ := hloc s hs
  have hn : {r | |g r| < |g s| + 1} ∈ 𝓝 s :=
    (hgc.continuousAt (hU.mem_nhds hs)).abs (Iio_mem_nhds (lt_add_one _))
  obtain ⟨T, hT, hTo, hsT⟩ := mem_nhds_iff.1 hn
  exact ⟨V ∩ T ∩ (U ∩ W), (hV.inter hTo).inter (hU.inter hW), ⟨⟨hsV, hsT⟩, hs, hsW⟩,
    inter_subset_right, fun r hr => (hT hr.1.2).le,
    hc.mono (inter_subset_left.trans inter_subset_left)⟩

/-- The limiting density is the derivative of the two macro limits. -/
theorem density_eq [∀ j, IsFiniteMeasure (A j)] [∀ j, IsFiniteMeasure (R j)]
    (hπ : Measurable π) (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s)
    (hU : IsOpen U) (hgc : ContinuousOn g U)
    (hloc : ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ CloseOn A R π g V)
    (hA : S03.WeakLimit (fun j => (A j).map π) A₀)
    (hR : S03.WeakLimit (fun j => (R j).map π) R₀) (hRU : R₀ Uᶜ = 0) :
    (fun s => ENNReal.ofReal (g s)) =ᵐ[R₀] A₀.rnDeriv R₀ := by
  have := hA.2.1
  have := hR.2.1
  choose! V hVo hsV hVU hVb hVc using fun s (hs : s ∈ U) =>
    good_nhd hgc hU hloc isOpen_univ hs (mem_univ s)
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun s : U => V s)
    fun s => hVo s s.2
  have hcov : (⋃ s ∈ T, V (s : M)) = U := by
    rw [hT]
    refine Subset.antisymm (iUnion_subset fun s => (hVU s s.2).trans inter_subset_left)
      fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, hsV s hs⟩
  have hr : A₀.restrict U = (R₀.withDensity fun s => ENNReal.ofReal (g s)).restrict U := by
    rw [← hcov]
    refine (Measure.restrict_biUnion_congr hTc).2 fun s _ => ?_
    exact restrict_eq (hVo s s.2) hg hg0 (hVb s s.2) A₀ R₀ fun φ hφ =>
      test_eq hπ hg (hVo s s.2) (hgc.mono ((hVU s s.2).trans inter_subset_left)) (hVb s s.2)
        (hVc s s.2) hA hR φ hφ
  have hd : (R₀.withDensity fun s => ENNReal.ofReal (g s)).restrict U =
      R₀.withDensity fun s => ENNReal.ofReal (g s) :=
    Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le hRU)
  refine Measure.eq_rnDeriv hg.ennreal_ofReal (s := A₀.restrict Uᶜ) ?_ ?_
  · exact ⟨U, hU.measurableSet, by simp [Measure.restrict_apply hU.measurableSet], hRU⟩
  · rw [← hd, ← hr, add_comm]
    exact (Measure.restrict_add_restrict_compl hU.measurableSet).symm

#print axioms density_eq
end CriticalFK.P1300
