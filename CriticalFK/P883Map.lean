import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Normed.Group.Bounded

/-! P883: joint weak convergence of a random element with a varying function of finitely many of
its coordinates. The functions converge along convergent points only; tightness is needed only for
the finitely many coordinates. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P883

section
variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- One on the ball of radius `R`, zero outside of the ball of radius `R + 1`. -/
def cutoff (R : ℝ) (x : X) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem cutoff_bounds (R : ℝ) (x : X) : 0 ≤ cutoff R x ∧ cutoff R x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- One minus the cutoff, as a test function. -/
def tailTest (R : ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => 1 - cutoff R x)
    (by unfold cutoff; fun_prop) 1 fun x => by
      have := cutoff_bounds R x
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

omit [ProperSpace X] in
theorem tail_small (ν : Measure X) [IsProbabilityMeasure ν] :
    Tendsto (fun R : ℕ => ∫ x, tailTest (R : ℝ) x ∂ν) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℕ => ∫ x, tailTest (R : ℝ) x ∂ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun R => (tailTest (R : ℝ)).continuous.aestronglyMeasurable) (integrable_const _)
      (fun R => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have := cutoff_bounds (R : ℝ) x
      change ‖1 - cutoff (R : ℝ) x‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with R hR
      change 0 = 1 - cutoff (R : ℝ) x
      rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one, sub_self]
  simpa using h

omit [ProperSpace X] in
/-- Bounded functions which tend to zero locally uniformly have small integrals along a weakly
convergent sequence. -/
theorem integral_small {ν : ℕ → Measure X} {ν₀ : Measure X} [∀ j, IsProbabilityMeasure (ν j)]
    [IsProbabilityMeasure ν₀]
    (hw : ∀ f : X →ᵇ ℝ, Tendsto (fun j => ∫ x, f x ∂ν j) atTop (𝓝 (∫ x, f x ∂ν₀)))
    {h : ℕ → X → ℝ} (hm : ∀ j, Measurable (h j)) {C : ℝ} (hC : ∀ j x, 0 ≤ h j x ∧ h j x ≤ C)
    (hu : ∀ R ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x, ‖x‖ ≤ R → h j x ≤ ε) :
    Tendsto (fun j => ∫ x, h j x ∂ν j) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (hC 0 0).1.trans (hC 0 0).2
  rw [Metric.tendsto_atTop']
  intro ε hε
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR⟩ := ((tail_small ν₀).eventually_lt_const hδ).exists
  have h1 := ((hw (tailTest (R : ℝ))).eventually_lt_const hR).and (hu (R + 1) (ε / 4) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨h2, h3⟩ := hN j hj.le
  have hi : Integrable (h j) (ν j) := Integrable.of_bound (hm j).aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hC j x).1]; exact (hC j x).2)
  have hit : Integrable (fun x => tailTest (R : ℝ) x) (ν j) := (tailTest (R : ℝ)).integrable _
  have h4 : ∫ x, h j x ∂ν j ≤ ∫ x, (ε / 4 + C * tailTest (R : ℝ) x) ∂ν j := by
    refine integral_mono hi ((integrable_const _).add (hit.const_mul C)) fun x => ?_
    change h j x ≤ ε / 4 + C * (1 - cutoff (R : ℝ) x)
    have hb := cutoff_bounds (R : ℝ) x
    by_cases hx : ‖x‖ ≤ R + 1
    · have := mul_nonneg hC0 (sub_nonneg.2 hb.2)
      linarith [h3 x hx]
    · rw [cutoff, max_eq_left ((min_le_right _ _).trans (by linarith))]
      linarith [(hC j x).2]
  rw [integral_add (integrable_const _) (hit.const_mul C), integral_const_mul] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  have h5 : C * ∫ x, tailTest (R : ℝ) x ∂ν j ≤ C * δ := mul_le_mul_of_nonneg_left h2.le hC0
  have h6 : C * δ ≤ ε / 2 := by
    simp only [δ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h0 : 0 ≤ ∫ x, h j x ∂ν j := integral_nonneg fun x => (hC j x).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- Convergence along convergent points is uniform on balls. -/
theorem ball_uniform {V : ℕ → X → ℝ} {W : X → ℝ} (hW : Continuous W)
    (hV : ∀ (k : ℕ → ℕ) (x : ℕ → X) (x₀ : X), Tendsto k atTop atTop → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => V (k n) (x n)) atTop (𝓝 (W x₀))) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, ‖x‖ ≤ R → |V j x - W x| ≤ ε := by
  have hl : TendstoLocallyUniformly V W atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro x₀
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have hu1 : Tendsto (fun n => (u n).1) atTop atTop := tendsto_fst.comp hu
    have hu2 : Tendsto (fun n => (u n).2) atTop (𝓝 x₀) := tendsto_snd.comp hu
    have h := ((hW.tendsto x₀).comp hu2).dist (hV _ _ _ hu1 hu2)
    rwa [dist_self] at h
  have hc := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : X) R)).1 (hl.tendstoLocallyUniformlyOn (s := Metric.closedBall 0 R))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hc ε hε] with j hj x hx
  have := hj x (by simpa using hx)
  rw [dist_comm, Real.dist_eq] at this
  exact this.le

/-- **Joint limit with a converging function of finitely many coordinates.** -/
theorem lift_weak {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    {μ : ℕ → Measure E} {ν : Measure E} (hp : ∀ j, IsProbabilityMeasure (μ j))
    (hν : IsProbabilityMeasure ν) (hw : S03.WeakLimit μ ν) {φ : E → X} (hφ : Continuous φ)
    {V : ℕ → X → ℝ} (hVm : ∀ j, Measurable (V j)) {W : X → ℝ} (hW : Continuous W)
    (hV : ∀ (k : ℕ → ℕ) (x : ℕ → X) (x₀ : X), Tendsto k atTop atTop → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => V (k n) (x n)) atTop (𝓝 (W x₀))) :
    S03.WeakLimit (fun j => (μ j).map fun z => (z, V j (φ z))) (ν.map fun z => (z, W (φ z))) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have hmV : ∀ j, Measurable fun z => (z, V j (φ z)) := fun j =>
    measurable_id.prodMk ((hVm j).comp hφ.measurable)
  have hcW : Continuous fun z => (z, W (φ z)) := continuous_id.prodMk (hW.comp hφ)
  have hpV : ∀ j, IsProbabilityMeasure ((μ j).map fun z => (z, V j (φ z))) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hmV j).aemeasurable).2 (hp j)
  have hpW : IsProbabilityMeasure (ν.map fun z => (z, W (φ z))) :=
    (Measure.isProbabilityMeasure_map_iff hcW.measurable.aemeasurable).2 hν
  refine ⟨fun j => inferInstance, inferInstance, ?_⟩
  let M : ℕ → ProbabilityMeasure (E × ℝ) := fun j => ⟨_, hpV j⟩
  let M₀ : ProbabilityMeasure (E × ℝ) := ⟨_, hpW⟩
  suffices h : Tendsto M atTop (𝓝 M₀) from
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hfc := hL.continuous
  change Tendsto (fun j => ∫ z, f z ∂(μ j).map fun z => (z, V j (φ z))) atTop
    (𝓝 (∫ z, f z ∂ν.map fun z => (z, W (φ z))))
  rw [integral_map hcW.measurable.aemeasurable hfc.aestronglyMeasurable]
  simp_rw [fun j => integral_map (hmV j).aemeasurable (μ := μ j) (f := f) hfc.aestronglyMeasurable]
  let g : E →ᵇ ℝ := ⟨⟨fun z => f (z, W (φ z)), hfc.comp hcW⟩, C, fun x y => hC _ _⟩
  have h1 : Tendsto (fun j => ∫ z, f (z, W (φ z)) ∂μ j) atTop (𝓝 (∫ z, f (z, W (φ z)) ∂ν)) :=
    hw.2.2 g
  let h : ℕ → X → ℝ := fun j x => min (L * |V j x - W x|) (max C 0)
  have hhm : ∀ j, Measurable (h j) := fun j =>
    ((continuous_abs.measurable.comp ((hVm j).sub hW.measurable)).const_mul _).min measurable_const
  have hpφ : ∀ j, IsProbabilityMeasure ((μ j).map φ) := fun j =>
    (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).2 (hp j)
  have hpφ0 : IsProbabilityMeasure (ν.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).2 hν
  have h2 : Tendsto (fun j => ∫ x, h j x ∂(μ j).map φ) atTop (𝓝 0) := by
    refine integral_small (ν₀ := ν.map φ) (fun q => ?_) hhm (C := max C 0)
      (fun j x => ⟨le_min (by positivity) (le_max_right _ _), min_le_right _ _⟩) fun R ε hε => ?_
    · simp_rw [fun j => integral_map hφ.measurable.aemeasurable (μ := μ j) (f := q)
        q.continuous.aestronglyMeasurable]
      rw [integral_map hφ.measurable.aemeasurable q.continuous.aestronglyMeasurable]
      exact hw.2.2 (q.compContinuous ⟨φ, hφ⟩)
    · filter_upwards [ball_uniform hW hV R (ε / (L + 1)) (by positivity)] with j hj x hx
      refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left (hj x hx) L.coe_nonneg).trans ?_)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [L.coe_nonneg]
  have hbd : ∀ {ρ : Measure E} [IsProbabilityMeasure ρ] {u : E → E × ℝ}, Measurable u →
      Integrable (fun z => f (u z)) ρ := by
    intro ρ _ u hu
    obtain ⟨z₀⟩ : Nonempty E := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      exact IsProbabilityMeasure.ne_zero ρ (Measure.eq_zero_of_isEmpty ρ)
    refine Integrable.of_bound (hfc.measurable.comp hu).aestronglyMeasurable
      (C + ‖f (z₀, 0)‖) (ae_of_all _ fun z => ?_)
    have h3 := hC (u z) (z₀, 0)
    rw [dist_eq_norm] at h3
    linarith [norm_le_norm_sub_add (f (u z)) (f (z₀, 0))]
  have h3 : Tendsto (fun j => (∫ z, f (z, V j (φ z)) ∂μ j) - ∫ z, f (z, W (φ z)) ∂μ j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) h2
    rw [← integral_sub (hbd (hmV j)) (hbd hcW.measurable),
      integral_map hφ.measurable.aemeasurable (hhm j).aestronglyMeasurable]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun z => ?_)
    · exact Integrable.of_bound ((hhm j).comp hφ.measurable).aestronglyMeasurable (max C 0)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (le_max_right _ _))]
          exact min_le_right _ _)
    · refine le_min ?_ ((hC _ _).trans (le_max_left _ _))
      have h4 := hL.dist_le_mul (z, V j (φ z)) (z, W (φ z))
      rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, Real.dist_eq] at h4
  simpa using h3.add h1

end
end CriticalFK.P883
