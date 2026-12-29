import CriticalFK.S16StatementsSampling
import CriticalFK.P190Countable
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! U8.7c, p. 152: weak continuity of the joint central sampler (loop
occurrence, separated opposite area ends, length phase). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P360
open S16 S09

section general
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

omit [TopologicalSpace X] in
theorem isProb_sampling (μ : Measure X) [IsFiniteMeasure μ] (h : 0 < μ univ) :
    IsProbabilityMeasure (samplingMeasure μ) :=
  ⟨by simp [samplingMeasure, ENNReal.inv_mul_cancel h.ne' (measure_ne_top μ _)]⟩

theorem isFinite_sampling (μ : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (samplingMeasure μ) := by
  by_cases h : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h]
    simp only [samplingMeasure, smul_zero]
    infer_instance
  · have := isProb_sampling μ (pos_iff_ne_zero.2 h)
    infer_instance

theorem mass_tendsto {μ : ℕ → Measure X} {ν : Measure X} (h : FiniteWeakly μ ν) :
    Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) := by
  have h1 := h.2.2 (fun _ => 1) continuous_const
    ((Bornology.isBounded_singleton (x := (1 : ℝ))).subset (by rintro _ ⟨_, rfl⟩; rfl))
  simpa using h1

omit [TopologicalSpace X] in
theorem real_univ_pos {ν : Measure X} [IsFiniteMeasure ν] (h : 0 < ν univ) : 0 < ν.real univ :=
  ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

theorem eventually_prob {μ : ℕ → Measure X} {ν : Measure X} (h : FiniteWeakly μ ν)
    (h0 : 0 < ν univ) : ∀ᶠ n in atTop, IsProbabilityMeasure (samplingMeasure (μ n)) := by
  have := h.2.1
  filter_upwards [(mass_tendsto h).eventually_const_lt (real_univ_pos h0)] with n hn
  have := h.1 n
  exact isProb_sampling _ (ENNReal.toReal_pos_iff.1 hn).1

/-- Normalization is weakly continuous away from zero mass. -/
theorem weak_sampling {μ : ℕ → Measure X} {ν : Measure X} (h : FiniteWeakly μ ν)
    (h0 : 0 < ν univ) :
    FiniteWeakly (fun n => samplingMeasure (μ n)) (samplingMeasure ν) := by
  have := h.2.1
  refine ⟨fun n => have := h.1 n; isFinite_sampling _, isFinite_sampling _, fun f hf hb => ?_⟩
  simp only [samplingMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  exact ((mass_tendsto h).inv₀ (real_univ_pos h0).ne').mul (h.2.2 f hf hb)

theorem weak_iff [OpensMeasurableSpace X] (μ : ℕ → ProbabilityMeasure X)
    (ν : ProbabilityMeasure X) :
    FiniteWeakly (fun n => (μ n : Measure X)) (ν : Measure X) ↔ Tendsto μ atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun h f => h.2.2 f f.continuous f.isBounded_range, fun h =>
    ⟨fun _ => inferInstance, inferInstance, fun f hf hb => ?_⟩⟩
  exact h (⟨⟨f, hf⟩, Metric.isBounded_range_iff.mp hb⟩ : BoundedContinuousFunction X ℝ)

theorem weak_shift {μ : ℕ → Measure X} {ν : Measure X} (h : FiniteWeakly μ ν) (N : ℕ) :
    FiniteWeakly (fun n => μ (n+N)) ν :=
  ⟨fun _ => h.1 _, h.2.1, fun f hf hb => (h.2.2 f hf hb).comp (tendsto_add_atTop_nat N)⟩

theorem weak_of_shift {μ : ℕ → Measure X} {ν : Measure X} (hμ : ∀ n, IsFiniteMeasure (μ n))
    (N : ℕ) (h : FiniteWeakly (fun n => μ (n+N)) ν) : FiniteWeakly μ ν :=
  ⟨hμ, h.2.1, fun f hf hb => (tendsto_add_atTop_iff_nat N).1 (h.2.2 f hf hb)⟩

/-- Products of normalized measures. -/
theorem weak_prod [SecondCountableTopology X] [SecondCountableTopology Y]
    [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.PseudoMetrizableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {a : ℕ → Measure X} {a₀ : Measure X} {b : ℕ → Measure Y} {b₀ : Measure Y}
    (ha : FiniteWeakly a a₀) (hb : FiniteWeakly b b₀) (ha0 : 0 < a₀ univ) (hb0 : 0 < b₀ univ) :
    FiniteWeakly (fun n => (samplingMeasure (a n)).prod (samplingMeasure (b n)))
      ((samplingMeasure a₀).prod (samplingMeasure b₀)) := by
  have := ha.2.1; have := hb.2.1
  have pa := isProb_sampling a₀ ha0
  have pb := isProb_sampling b₀ hb0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_prob ha ha0).and (eventually_prob hb hb0))
  refine weak_of_shift (fun n => ?_) N ?_
  · have := ha.1 n; have := hb.1 n
    have := isFinite_sampling (a n); have := isFinite_sampling (b n)
    infer_instance
  let A : ℕ → ProbabilityMeasure X := fun n => ⟨samplingMeasure (a (n+N)), (hN _ (by omega)).1⟩
  let B : ℕ → ProbabilityMeasure Y := fun n => ⟨samplingMeasure (b (n+N)), (hN _ (by omega)).2⟩
  have hA : Tendsto A atTop (𝓝 ⟨samplingMeasure a₀, pa⟩) :=
    (weak_iff _ _).1 (weak_shift (weak_sampling ha ha0) N)
  have hB : Tendsto B atTop (𝓝 ⟨samplingMeasure b₀, pb⟩) :=
    (weak_iff _ _).1 (weak_shift (weak_sampling hb hb0) N)
  exact (weak_iff (fun n => (A n).prod (B n)) _).2
    ((ProbabilityMeasure.continuous_prod.tendsto _).comp (hA.prodMk_nhds hB))

/-- Restriction to a continuity set. -/
theorem weak_restrict [HasOuterApproxClosed X] [OpensMeasurableSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} (h : FiniteWeakly μ ν) [IsProbabilityMeasure ν]
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) {E : Set X}
    (h0 : ν (frontier E) = 0) :
    FiniteWeakly (fun n => (μ n).restrict E) (ν.restrict E) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  refine weak_of_shift (fun n => have := h.1 n; inferInstance) N ?_
  have hs := weak_shift h N
  have hP : ∀ n, IsProbabilityMeasure (μ (n+N)) := fun n => hN _ (by omega)
  refine P190.finiteWeakly_of_open (fun n => inferInstance) inferInstance ?_ fun G hG => ?_
  · simp only [Measure.real, Measure.restrict_apply_univ]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_null_frontier (fun G hG => P190.open_le_liminf hs hG) h0)
  · rw [Measure.restrict_apply hG.measurableSet]
    have h1 : ν (G ∩ E) ≤ ν (G ∩ interior E) := by
      refine (measure_mono (t := (G ∩ interior E) ∪ frontier E) ?_).trans
        ((measure_union_le _ _).trans (by rw [h0, add_zero]))
      rintro x ⟨hx, hx'⟩
      by_cases hi : x ∈ interior E
      · exact .inl ⟨hx, hi⟩
      · exact .inr ⟨subset_closure hx', hi⟩
    refine h1.trans ((P190.open_le_liminf hs (hG.inter isOpen_interior)).trans ?_)
    refine liminf_le_liminf (.of_forall fun n => ?_)
    change _ ≤ (μ (n+N)).restrict E G
    rw [Measure.restrict_apply hG.measurableSet]
    exact measure_mono (inter_subset_inter_right _ interior_subset)

end general

/-- Integration against a mixture over finitely many occurrences. -/
theorem bind_fin {l : ℕ} {Y : Type*} [MeasurableSpace Y] (m : Measure (Fin l))
    (R : Fin l → Measure Y) :
    m.bind (fun i => (R i).map (fun e => (i, e))) =
      ∑ i, m {i} • (R i).map (fun e => (i, e)) := by
  ext s hs
  rw [Measure.bind_apply hs (Measurable.of_discrete).aemeasurable, lintegral_fintype]
  simp [mul_comm]

/-- Mixtures over finitely many matched occurrences are weakly continuous. -/
theorem weak_mixture {l : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    {m : ℕ → Measure (Fin l)} {m₀ : Measure (Fin l)}
    {R : ℕ → Fin l → Measure Y} {R₀ : Fin l → Measure Y} (hm : FiniteWeakly m m₀)
    (hR : ∀ i, FiniteWeakly (fun n => R n i) (R₀ i)) :
    FiniteWeakly (fun n => (m n).bind (fun i => (R n i).map (fun e => (i, e))))
      (m₀.bind (fun i => (R₀ i).map (fun e => (i, e)))) := by
  have fin : ∀ (a : Measure (Fin l)) (Q : Fin l → Measure Y), IsFiniteMeasure a →
      (∀ i, IsFiniteMeasure (Q i)) →
      IsFiniteMeasure (∑ i, a {i} • (Q i).map (fun e => (i, e))) := by
    intro a Q ha hQ
    refine ⟨?_⟩
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.sum_lt_top.2 fun i _ =>
      ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  have int : ∀ (a : Measure (Fin l)) (Q : Fin l → Measure Y), IsFiniteMeasure a →
      (∀ i, IsFiniteMeasure (Q i)) → ∀ f : Fin l × Y → ℝ, Continuous f →
      Bornology.IsBounded (range f) →
      ∫ x, f x ∂(∑ i, a {i} • (Q i).map (fun e => (i, e))) =
        ∑ i, a.real {i} * ∫ y, f (i, y) ∂Q i := by
    intro a Q ha hQ f hf hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    rw [integral_finsetSum_measure fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul_measure, integral_map measurable_prodMk_left.aemeasurable
        hf.aestronglyMeasurable]
      rfl
    · exact (Integrable.of_bound hf.aestronglyMeasurable M
        (ae_of_all _ fun x => hM _ (mem_range_self x))).smul_measure (measure_ne_top _ _)
  simp only [bind_fin]
  refine ⟨fun n => fin _ _ (hm.1 n) fun i => (hR i).1 n,
    fin _ _ hm.2.1 fun i => (hR i).2.1, fun f hf hb => ?_⟩
  rw [int _ _ hm.2.1 (fun i => (hR i).2.1) f hf hb]
  simp only [fun n => int _ _ (hm.1 n) (fun i => (hR i).1 n) f hf hb]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Tendsto.mul ?_ ((hR i).2.2 _ (by fun_prop) (hb.subset ?_))
  · have h1 := hm.2.2 (indicator {i} fun _ => 1) continuous_of_discreteTopology
      ((Metric.isBounded_Icc (0 : ℝ) 1).subset (by
        rintro _ ⟨j, rfl⟩
        by_cases hj : j ∈ ({i} : Set (Fin l)) <;> simp [indicator, hj]))
    simpa only [integral_indicator_const _ (MeasurableSet.of_discrete (s := ({i} : Set (Fin l)))),
      smul_eq_mul, mul_one] using h1
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, rfl⟩

theorem centralSamplerContinuity : CentralSamplerContinuity := by
  intro l loops loops₀ plus minus plus₀ minus₀ phase phase₀ E _ hl hl0 h
  refine weak_mixture (weak_sampling hl hl0) fun i => ?_
  obtain ⟨hp, hm, hph, hpos, hfr, hph0⟩ := h i
  have := hp.2.1; have := hm.2.1
  have hu : 0 < (plus₀ i).prod (minus₀ i) univ := hpos.trans_le (measure_mono (subset_univ _))
  rw [← univ_prod_univ, Measure.prod_prod] at hu
  have hp0 : 0 < plus₀ i univ := pos_iff_ne_zero.2 (left_ne_zero_of_mul hu.ne')
  have hm0 : 0 < minus₀ i univ := pos_iff_ne_zero.2 (right_ne_zero_of_mul hu.ne')
  have := isProb_sampling _ hp0; have := isProb_sampling _ hm0
  have key : ∀ s, ((samplingMeasure (plus₀ i)).prod (samplingMeasure (minus₀ i))) s =
      (plus₀ i univ)⁻¹ * ((minus₀ i univ)⁻¹ * (plus₀ i).prod (minus₀ i) s) := by
    intro s
    simp only [samplingMeasure, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  have hr := weak_restrict (weak_prod hp hm hp0 hm0)
    (((eventually_prob hp hp0).and (eventually_prob hm hm0)).mono fun n hn => by
      have := hn.1; have := hn.2; infer_instance) (by rw [key, hfr]; simp)
  refine weak_prod hr hph ?_ hph0
  rw [Measure.restrict_apply_univ, key]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hpos.ne').ne'

end CriticalFK.P360
