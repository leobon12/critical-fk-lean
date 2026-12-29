import CriticalFK.P454Square
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! P454, step 6: finite measures on the closed quadrant and their Laplace transforms. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P454

def OnQ (M : Measure (ℝ × ℝ)) : Prop := ∀ᵐ p ∂M, 0 ≤ p.1 ∧ 0 ≤ p.2

/-- Laplace transform in the plane. -/
def lap2 (M : Measure (ℝ × ℝ)) (a b : ℝ) : ℝ := ∫ p, Real.exp (-(a * p.1 + b * p.2)) ∂M

def eMap (p : ℝ × ℝ) : ℝ × ℝ := (Real.exp (-p.1), Real.exp (-p.2))
def lMap (p : ℝ × ℝ) : ℝ × ℝ := (-Real.log p.1, -Real.log p.2)

lemma eMap_meas : Measurable eMap := by unfold eMap; fun_prop
lemma lMap_meas : Measurable lMap := by
  unfold lMap; exact (Real.measurable_log.comp measurable_fst).neg.prodMk (Real.measurable_log.comp measurable_snd).neg
lemma l_e (p : ℝ × ℝ) : lMap (eMap p) = p := by simp [lMap, eMap]

lemma onSq_map {M : Measure (ℝ × ℝ)} (h : OnQ M) : OnSq (M.map eMap) := by
  unfold OnSq
  rw [ae_map_iff eMap_meas.aemeasurable (show MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1} from
    measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [h] with p hp
  simp only [eMap, mem_Icc, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact ⟨⟨(Real.exp_pos _).le, hp.1⟩, (Real.exp_pos _).le, hp.2⟩

lemma moment {M : Measure (ℝ × ℝ)} (i j : ℕ) : ∫ p, p.1 ^ i * p.2 ^ j ∂(M.map eMap) = lap2 M i j := by
  rw [integral_map eMap_meas.aemeasurable (by fun_prop), lap2]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [eMap, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

/-- **Convergence**: functions of the form `f(e^{-a}) g(e^{-b})`. -/
theorem q_conv {M : ℕ → Measure (ℝ × ℝ)} {M' : Measure (ℝ × ℝ)} [∀ k, IsFiniteMeasure (M k)] [IsFiniteMeasure M']
    (h : ∀ k, OnQ (M k)) (h' : OnQ M')
    (hm : ∀ i j : ℕ, Tendsto (fun k => lap2 (M k) i j) atTop (𝓝 (lap2 M' i j)))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hfm : Measurable f)
    (hgm : Measurable g) :
    Tendsto (fun k => ∫ p, f (Real.exp (-p.1)) * g (Real.exp (-p.2)) ∂M k) atTop
      (𝓝 (∫ p, f (Real.exp (-p.1)) * g (Real.exp (-p.2)) ∂M')) := by
  have := sq_conv (fun k => onSq_map (h k)) (onSq_map h') (by simpa only [moment] using hm) hf hg
  have hfg : Measurable fun p : ℝ × ℝ => f p.1 * g p.2 := (hfm.comp measurable_fst).mul (hgm.comp measurable_snd)
  simpa only [integral_map eMap_meas.aemeasurable hfg.aestronglyMeasurable, eMap] using this

/-- **Uniqueness.** -/
theorem q_uniq {M M' : Measure (ℝ × ℝ)} [IsFiniteMeasure M] [IsFiniteMeasure M'] (h : OnQ M) (h' : OnQ M')
    (hm : ∀ i j : ℕ, lap2 M i j = lap2 M' i j) : M = M' := by
  have := sq_uniq (onSq_map h) (onSq_map h') (by simpa only [moment] using hm)
  have e (N : Measure (ℝ × ℝ)) : (N.map eMap).map lMap = N := by
    rw [Measure.map_map lMap_meas eMap_meas]
    have : lMap ∘ eMap = id := funext l_e
    rw [this, Measure.map_id]
  rw [← e M, ← e M', this]

lemma lap2_int {M : Measure (ℝ × ℝ)} [IsFiniteMeasure M] (h : OnQ M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun p => Real.exp (-(a * p.1 + b * p.2))) M := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (h.mono fun p hp => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have := mul_nonneg ha hp.1
  have := mul_nonneg hb hp.2
  linarith

instance : CompactSpace (ProbabilityMeasure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := inferInstance

/-- Convergence of the transforms of probability measures at all real points gives a limit on the square. -/
lemma sq_exists {M : ℕ → Measure (ℝ × ℝ)} [∀ k, IsProbabilityMeasure (M k)] (h : ∀ k, OnQ (M k)) {c : ℝ → ℝ → ℝ}
    (hc : ∀ a b, 0 ≤ a → 0 ≤ b → Tendsto (fun k => lap2 (M k) a b) atTop (𝓝 (c a b))) :
    ∃ ρ : Measure (ℝ × ℝ), IsProbabilityMeasure ρ ∧ OnSq ρ ∧
      ∀ a b, 0 ≤ a → 0 ≤ b → ∫ p, p.1 ^ a * p.2 ^ b ∂ρ = c a b := by
  let pr : ℝ × ℝ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := fun p =>
    (projIcc 0 1 zero_le_one (Real.exp (-p.1)), projIcc 0 1 zero_le_one (Real.exp (-p.2)))
  have hpr : Measurable pr := by
    refine Continuous.measurable ?_
    exact (continuous_projIcc.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))
  let N : ℕ → ProbabilityMeasure (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := fun k =>
    ⟨(M k).map pr, (Measure.isProbabilityMeasure_map_iff hpr.aemeasurable).2 inferInstance⟩
  obtain ⟨L, -, hL⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map N) (by simp)
  have hL : Tendsto N (hyperfilter ℕ) (𝓝 L) := hL
  let co : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ × ℝ := fun q => (q.1, q.2)
  have hco : Measurable co := by simp only [co]; fun_prop
  refine ⟨(L : Measure _).map co, (Measure.isProbabilityMeasure_map_iff hco.aemeasurable).2 inferInstance, ?_, ?_⟩
  · unfold OnSq
    rw [ae_map_iff hco.aemeasurable (show MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1} from
      measurableSet_Icc.prod measurableSet_Icc)]
    exact ae_of_all _ fun q => ⟨q.1.2, q.2.2⟩
  · intro a b ha hb
    have hcont : Continuous fun q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (q.1 : ℝ) ^ a * (q.2 : ℝ) ^ b :=
      ((Real.continuous_rpow_const ha).comp (by fun_prop)).mul ((Real.continuous_rpow_const hb).comp (by fun_prop))
    have hm : Measurable fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b :=
      (((Real.continuous_rpow_const ha).comp continuous_fst).mul
        ((Real.continuous_rpow_const hb).comp continuous_snd)).measurable
    rw [integral_map hco.aemeasurable hm.aestronglyMeasurable]
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hL
      (BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩)
    refine tendsto_nhds_unique (h1.congr fun k => ?_) ((hc a b ha hb).mono_left Nat.hyperfilter_le_atTop)
    change ∫ q, (q.1 : ℝ) ^ a * (q.2 : ℝ) ^ b ∂((M k).map pr) = _
    rw [integral_map hpr.aemeasurable hcont.aestronglyMeasurable, lap2]
    refine integral_congr_ae ((h k).mono fun p hp => ?_)
    have e1 : ((projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-p.1)) : Icc (0 : ℝ) 1) : ℝ) = Real.exp (-p.1) := by
      rw [projIcc_of_mem zero_le_one ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hp.1])⟩]
    have e2 : ((projIcc (0 : ℝ) 1 zero_le_one (Real.exp (-p.2)) : Icc (0 : ℝ) 1) : ℝ) = Real.exp (-p.2) := by
      rw [projIcc_of_mem zero_le_one ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hp.2])⟩]
    simp only [pr, e1, e2, ← Real.exp_mul, ← Real.exp_add]
    congr 1; ring

lemma tendsto_rpow_ind {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => x ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 (if 0 < x then 1 else 0)) := by
  split_ifs with h
  · have := (Real.continuousAt_const_rpow (b := 0) h.ne').tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  · have : x = 0 := le_antisymm (not_lt.1 h) hx.1
    subst this
    refine tendsto_const_nhds.congr fun n => ?_
    rw [Real.zero_rpow (by positivity)]

/-- **Existence**: if the limit is continuous at the corner, it is the transform of a probability measure on the quadrant. -/
theorem q_exists {M : ℕ → Measure (ℝ × ℝ)} [∀ k, IsProbabilityMeasure (M k)] (h : ∀ k, OnQ (M k)) {c : ℝ → ℝ → ℝ}
    (hc : ∀ a b, 0 ≤ a → 0 ≤ b → Tendsto (fun k => lap2 (M k) a b) atTop (𝓝 (c a b)))
    (h1 : Tendsto (fun n : ℕ => c (1 / ((n : ℝ) + 1)) 0) atTop (𝓝 1))
    (h2 : Tendsto (fun n : ℕ => c 0 (1 / ((n : ℝ) + 1))) atTop (𝓝 1)) :
    ∃ M' : Measure (ℝ × ℝ), IsProbabilityMeasure M' ∧ OnQ M' ∧ ∀ a b, 0 ≤ a → 0 ≤ b → lap2 M' a b = c a b := by
  obtain ⟨ρ, hρ, hs, hr⟩ := sq_exists h hc
  have aux (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hfs : ∀ᵐ p ∂ρ, f p ∈ Icc (0 : ℝ) 1)
      (ht : Tendsto (fun n : ℕ => ∫ p, f p ^ (1 / ((n : ℝ) + 1)) ∂ρ) atTop (𝓝 1)) : ∀ᵐ p ∂ρ, 0 < f p := by
    have hS : MeasurableSet {p | 0 < f p} := measurableSet_lt measurable_const hf
    have h3 : Tendsto (fun n : ℕ => ∫ p, f p ^ (1 / ((n : ℝ) + 1)) ∂ρ) atTop
        (𝓝 (∫ p, (if 0 < f p then (1 : ℝ) else 0) ∂ρ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => ((Real.continuous_rpow_const (by positivity)).measurable.comp hf).aestronglyMeasurable)
        (integrable_const _) (fun n => hfs.mono fun p hp => ?_) (hfs.mono fun p hp => tendsto_rpow_ind hp)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.1 _)]
      exact Real.rpow_le_one hp.1 hp.2 (by positivity)
    have h4 := tendsto_nhds_unique h3 ht
    have e : (fun p => if 0 < f p then (1 : ℝ) else 0) = {p | 0 < f p}.indicator 1 := by
      funext p; simp [indicator]
    rw [e, integral_indicator_one hS] at h4
    rw [ae_iff]
    have h5 := prob_compl_eq_zero_iff hS (μ := ρ)
    refine h5.2 ?_
    rw [measureReal_def] at h4
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ {p | 0 < f p}), h4, ENNReal.ofReal_one]
  have p1 : ∀ᵐ p ∂ρ, 0 < p.1 := aux _ measurable_fst (hs.mono fun p hp => hp.1)
    (h1.congr fun n => by rw [← hr _ 0 (by positivity) le_rfl]; simp)
  have p2 : ∀ᵐ p ∂ρ, 0 < p.2 := aux _ measurable_snd (hs.mono fun p hp => hp.2)
    (h2.congr fun n => by rw [← hr 0 _ le_rfl (by positivity)]; simp)
  refine ⟨ρ.map lMap, (Measure.isProbabilityMeasure_map_iff lMap_meas.aemeasurable).2 hρ, ?_, fun a b ha hb => ?_⟩
  · unfold OnQ
    rw [ae_map_iff lMap_meas.aemeasurable (show MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} from
      measurableSet_Ici.prod measurableSet_Ici)]
    filter_upwards [hs] with p hp
    exact ⟨neg_nonneg.2 (Real.log_nonpos hp.1.1 hp.1.2), neg_nonneg.2 (Real.log_nonpos hp.2.1 hp.2.2)⟩
  · rw [← hr a b ha hb, lap2, integral_map lMap_meas.aemeasurable (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [p1, p2] with p h1 h2
    rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_add]
    simp only [lMap]; congr 1; ring

end CriticalFK.P454
