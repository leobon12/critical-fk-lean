import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! P433, part A: weak convergence of finite measures on `ℝ` and `ℂ`: integrands and maps which move with the index, and vague
convergence on an open set together with tightness. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace CriticalFK.P433

variable {X Y : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A cut-off function of a compact set. -/
theorem exists_cut {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ c : C(X, ℝ), HasCompactSupport c ∧ tsupport c ⊆ U ∧ (∀ x ∈ K, c x = 1) ∧ ∀ x, c x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨c, h1, h2, h3, h4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  exact ⟨c, h2, h3, fun x hx => h1 hx, h4⟩

omit [ProperSpace X] in
theorem finite_ball (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ μ.real (Metric.closedBall x₀ R)ᶜ < ε := by
  have h : Tendsto (fun n : ℕ => μ.real (Metric.closedBall x₀ (n : ℝ))ᶜ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => μ (Metric.closedBall x₀ (n : ℝ))ᶜ) atTop (𝓝 (μ (⋂ n : ℕ, (Metric.closedBall x₀ (n : ℝ))ᶜ))) :=
      tendsto_measure_iInter_atTop (fun n => Metric.isClosed_closedBall.measurableSet.compl.nullMeasurableSet)
        (fun a b hab => compl_subset_compl.2 (Metric.closedBall_subset_closedBall (by exact_mod_cast hab))) ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ n : ℕ, (Metric.closedBall x₀ (n : ℝ))ᶜ) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀)
      exact mem_iInter.1 hx n (Metric.mem_closedBall.2 hn)
    rw [h2, measure_empty] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨n, h1, h2⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  exact ⟨n, by exact_mod_cast h2, h1⟩

/-- Weak convergence, integrands which converge locally uniformly. -/
theorem tendsto_int {T : Type} {l : Filter T} {m : T → FiniteMeasure X} {μ : FiniteMeasure X} (h : Tendsto m l (𝓝 μ))
    {g : T → X → ℝ} {g₀ : X → ℝ} (hg : ∀ t, Measurable (g t)) (hg₀ : Continuous g₀) {M : ℝ} (hM : ∀ t x, |g t x| ≤ M)
    (hM₀ : ∀ x, |g₀ x| ≤ M) (hu : ∀ K : Set X, IsCompact K → TendstoUniformlyOn g g₀ l K) :
    Tendsto (fun t => ∫ x, g t x ∂(m t : Measure X)) l (𝓝 (∫ x, g₀ x ∂(μ : Measure X))) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have e : ∀ (ν : Measure X) (f : X → ℝ), ∫ x, f x ∂ν = 0 := fun ν f => by
      rw [Measure.eq_zero_of_isEmpty ν, integral_zero_measure]
    simp only [e]; exact tendsto_const_nhds
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM₀ x₀)
  have hI := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h
  let G₀ : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g₀ hg₀ M hM₀
  have h0 : Tendsto (fun t => ∫ x, g₀ x ∂(m t : Measure X)) l (𝓝 (∫ x, g₀ x ∂(μ : Measure X))) := hI G₀
  have i1 : ∀ (ν : FiniteMeasure X) (f : X → ℝ) (C : ℝ), Measurable f → (∀ x, |f x| ≤ C) → Integrable f (ν : Measure X) :=
    fun ν f C hf hC => (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  suffices hd : Tendsto (fun t => ∫ x, g t x ∂(m t : Measure X) - ∫ x, g₀ x ∂(m t : Measure X)) l (𝓝 0) by
    simpa using hd.add h0
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmass : Tendsto (fun t => (m t : Measure X).real univ) l (𝓝 ((μ : Measure X).real univ)) := by
    have := hI (BoundedContinuousFunction.const X 1)
    simpa using this
  set A := (μ : Measure X).real univ + 1 with hA
  have hA0 : 0 < A := by have := measureReal_nonneg (μ := (μ : Measure X)) (s := univ); linarith
  obtain ⟨R, -, hR⟩ := finite_ball (μ : Measure X) x₀ (ε := ε / (4 * (2 * M + 1))) (by positivity)
  obtain ⟨c, hc1, -, hc2, hc3⟩ := exists_cut (isCompact_closedBall x₀ R) isOpen_univ (subset_univ _)
  have hcb : ∀ x, |1 - c x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hc3 x).2], by linarith [(hc3 x).1]⟩
  let C₁ : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => 1 - c x) (continuous_const.sub c.continuous) 1 hcb
  have h1 : Tendsto (fun t => ∫ x, (1 - c x) ∂(m t : Measure X)) l (𝓝 (∫ x, (1 - c x) ∂(μ : Measure X))) := hI C₁
  have h2 : ∫ x, (1 - c x) ∂(μ : Measure X) < ε / (4 * (2 * M + 1)) := by
    refine lt_of_le_of_lt ?_ hR
    rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet.compl]
    refine integral_mono (i1 μ _ 1 (continuous_const.sub c.continuous).measurable hcb)
      ((integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet.compl) fun x => ?_
    by_cases hx : x ∈ Metric.closedBall x₀ R
    · rw [indicator_of_notMem (by simpa using hx)]; simp [hc2 x hx]
    · rw [indicator_of_mem (by simpa using hx)]; simp only [Pi.one_apply]; linarith [(hc3 x).1]
  have h3 := (Metric.tendstoUniformlyOn_iff.1 (hu _ hc1.isCompact)) (ε / (2 * A)) (by positivity)
  filter_upwards [h1.eventually (gt_mem_nhds h2), hmass.eventually (gt_mem_nhds (show _ < A by linarith)), h3] with t a1 a2 a3
  rw [Real.dist_eq, sub_zero, ← integral_sub (i1 _ _ M (hg t) (hM t)) (i1 _ _ M hg₀.measurable hM₀)]
  have hb : ∀ x, |g t x - g₀ x| ≤ ε / (2 * A) + 2 * M * (1 - c x) := fun x => by
    by_cases hx : x ∈ tsupport c
    · have := a3 x hx
      rw [Real.dist_eq, abs_sub_comm] at this
      have h5 : 0 ≤ 2 * M * (1 - c x) := mul_nonneg (by linarith) (by linarith [(hc3 x).2])
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hx]
      have h5 : |g t x - g₀ x| ≤ M + M := (abs_sub _ _).trans (add_le_add (hM t x) (hM₀ x))
      have : 0 ≤ ε / (2 * A) := by positivity
      linarith
  have i2 : Integrable (fun x => ε / (2 * A) + 2 * M * (1 - c x)) (m t : Measure X) :=
    (integrable_const _).add ((i1 _ _ 1 (continuous_const.sub c.continuous).measurable hcb).const_mul _)
  calc |∫ x, (g t x - g₀ x) ∂(m t : Measure X)| ≤ ∫ x, (ε / (2 * A) + 2 * M * (1 - c x)) ∂(m t : Measure X) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) i2 (ae_of_all _ hb))
    _ = (m t : Measure X).real univ * (ε / (2 * A)) + 2 * M * ∫ x, (1 - c x) ∂(m t : Measure X) := by
        have j := integral_add (μ := (m t : Measure X)) (integrable_const (ε / (2 * A)))
          ((i1 (m t) (fun x => 1 - c x) 1 (continuous_const.sub c.continuous).measurable hcb).const_mul (2 * M))
        rw [integral_const, integral_const_mul, smul_eq_mul] at j
        exact j
    _ < ε := by
        have b1 : (m t : Measure X).real univ * (ε / (2 * A)) ≤ A * (ε / (2 * A)) :=
          mul_le_mul_of_nonneg_right a2.le (by positivity)
        have b2 : A * (ε / (2 * A)) = ε / 2 := by field_simp
        have b3 : 2 * M * ∫ x, (1 - c x) ∂(m t : Measure X) ≤ 2 * M * (ε / (4 * (2 * M + 1))) :=
          mul_le_mul_of_nonneg_left a1.le (by linarith)
        have b4 : 2 * M * (ε / (4 * (2 * M + 1))) ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith

/-- Weak convergence, maps which depend continuously on a parameter. -/
theorem tendsto_map {T Θ : Type} [TopologicalSpace Θ] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {l : Filter T} {m : T → FiniteMeasure X} {μ : FiniteMeasure X} (h : Tendsto m l (𝓝 μ)) {F : Θ → X → Y}
    (hF : Continuous (Function.uncurry F)) {θ : T → Θ} {θ₀ : Θ} (hθ : Tendsto θ l (𝓝 θ₀)) :
    Tendsto (fun t => (m t).map (F (θ t))) l (𝓝 (μ.map (F θ₀))) := by
  have hc : ∀ t, Continuous (F t) := fun t => hF.comp (Continuous.prodMk_right t)
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  have e : ∀ (ν : FiniteMeasure X) (s : Θ), ∫ y, f y ∂((ν.map (F s) : FiniteMeasure Y) : Measure Y) = ∫ x, f (F s x) ∂(ν : Measure X) :=
    fun ν s => by
      rw [FiniteMeasure.toMeasure_map]
      exact integral_map (hc s).measurable.aemeasurable f.continuous.stronglyMeasurable.aestronglyMeasurable
  simp only [e]
  refine tendsto_int h (fun t => (f.continuous.comp (hc _)).measurable) (f.continuous.comp (hc _)) (M := ‖f‖) (fun t x => f.norm_coe_le_norm _)
    (fun x => f.norm_coe_le_norm _) fun K hK => ?_
  have h1 : Continuous (Function.uncurry fun s x => f (F s x)) := f.continuous.comp hF
  have h2 : TendstoUniformlyOn (fun s x => f (F s x)) (fun x => f (F θ₀ x)) (𝓝 θ₀) K := by
    have := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      ((ContinuousMap.curry ⟨_, h1⟩).continuous.tendsto θ₀) K hK
    exact this
  exact fun u hu => hθ.eventually (h2 u hu)

/-- Vague convergence on an open set, without loss of mass at its boundary and at infinity. -/
theorem tendsto_of_vague {T : Type} {l : Filter T} {m : T → FiniteMeasure X} {μ : FiniteMeasure X} {D : Set X} (hD : IsOpen D)
    (hμ : (μ : Measure X) Dᶜ = 0)
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D →
      Tendsto (fun t => ∫ x, f x ∂(m t : Measure X)) l (𝓝 (∫ x, f x ∂(μ : Measure X))))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ K ⊆ D ∧ ∀ᶠ t in l, (m t : Measure X).real Kᶜ ≤ ε) :
    Tendsto m l (𝓝 μ) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := ‖f‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hη : 0 < ε / (4 * (M + 1)) := by positivity
  obtain ⟨K₁, k1, k2, k3⟩ := ht _ hη
  obtain ⟨K₂, l1, l2, l3⟩ := hD.measurableSet.exists_isCompact_sdiff_lt (μ := (μ : Measure X)) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 hη).ne'
  have l4 : (μ : Measure X).real K₂ᶜ ≤ ε / (4 * (M + 1)) := by
    refine ENNReal.toReal_le_of_le_ofReal hη.le ?_
    calc (μ : Measure X) K₂ᶜ ≤ (μ : Measure X) (D \ K₂ ∪ Dᶜ) := measure_mono fun x hx => by
          by_cases h : x ∈ D
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr h
      _ ≤ (μ : Measure X) (D \ K₂) + (μ : Measure X) Dᶜ := measure_union_le _ _
      _ ≤ _ := by rw [hμ, add_zero]; exact l3.le
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_cut (k1.union l2) hD (union_subset k2 l1)
  have i1 : ∀ (ν : FiniteMeasure X) (g : X → ℝ) (C : ℝ), Continuous g → (∀ x, |g x| ≤ C) → Integrable g (ν : Measure X) :=
    fun ν g C hg hC => (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)
  have hcf : Continuous fun x => c x * f x := c.continuous.mul f.continuous
  have h1 := hv (fun x => c x * f x) hcf (c1.mul_right) ((tsupport_mul_subset_left).trans c2)
  have key : ∀ (ν : FiniteMeasure X) (K : Set X), IsCompact K → K ⊆ K₁ ∪ K₂ → (ν : Measure X).real Kᶜ ≤ ε / (4 * (M + 1)) →
      |∫ x, f x ∂(ν : Measure X) - ∫ x, c x * f x ∂(ν : Measure X)| ≤ ε / 4 := fun ν K hK hKK h => by
    have b1 : ∀ x, |c x * f x| ≤ M := fun x => by
      rw [abs_mul, abs_of_nonneg (c4 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (c4 x).2).trans (f.norm_coe_le_norm x)
    rw [← integral_sub (i1 ν _ M f.continuous f.norm_coe_le_norm) (i1 ν _ M hcf b1)]
    have b2 : ∀ x, |f x - c x * f x| ≤ Kᶜ.indicator (fun _ => M) x := fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_notMem (by simpa using hx), c3 x (hKK hx)]; simp
      · rw [indicator_of_mem (by simpa using hx), show f x - c x * f x = (1 - c x) * f x by ring, abs_mul,
          abs_of_nonneg (by linarith [(c4 x).2])]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(c4 x).1])).trans (f.norm_coe_le_norm x)
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
      ((integrable_const M).indicator hK.measurableSet.compl) (ae_of_all _ b2)).trans ?_)
    rw [integral_indicator_const _ hK.measurableSet.compl, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h hM0).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [k3, (Metric.tendsto_nhds.1 h1) (ε / 4) (by positivity)] with t a1 a2
  rw [Real.dist_eq] at a2 ⊢
  have b1 := abs_le.1 (key (m t) K₁ k1 subset_union_left a1)
  have b2 := abs_le.1 (key μ K₂ l2 subset_union_right l4)
  have b3 := abs_lt.1 a2
  exact abs_lt.2 ⟨by linarith [b1.1, b2.2, b3.1], by linarith [b1.2, b2.1, b3.2]⟩

end CriticalFK.P433
