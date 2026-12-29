import CriticalFK.P1333Words

/-! The completion stage given integers, discrepancies and lengths: all nuisance words at once. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

abbrev WordTests (c : FiniteChartCode) := Fin c.key.schema.sweeps → S12.SidePath →ᵇ ℝ

/-- Discrepancies, integers, and lengths of the nuisance words. -/
def lengthsOf (c : FiniteChartCode) (n : NuisanceStage c) :
    F07.IntVec c.key.schema.chunks × F07.IntVec c.firsts × (Fin c.key.schema.sweeps → ℕ) :=
  (n.1, n.2.1, fun i => (n.2.2 i).length)

/-- Product of the damped readings of the nuisance words. -/
def wordTest (c : FiniteChartCode) (m : ℕ) (P : ℝ) (h : WordTests c) (n : NuisanceStage c) : ℝ :=
  ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else damp m P (h i) (n.2.2 i)

def wordTestMean (c : FiniteChartCode) (m : ℕ) (P : ℝ) (h : WordTests c)
    (n : NuisanceStage c) : ℝ :=
  ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else
    dampMean m P (h i) (n.2.2 i).length (endOf c n.2.1 i.val)

def headMass (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts) : ℝ≥0∞ :=
  (∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))) *
  S13.fiberMass (completionFiber c a e) P 1 0 Y

theorem mass_split (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (n : NuisanceStage c) :
    nuisanceMass c P a n =
      headMass c P a n.1 n.2.1 * ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i) := rfl

theorem fibre_law (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (a : BlockAtoms c)
    (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts)
    (N : Fin c.key.schema.sweeps → ℕ) :
    (S13.atomicLaw (nuisanceMass c P a)).restrict (lengthsOf c ⁻¹' {(e, Y, N)}) =
      headMass c P a e Y • (Measure.pi fun i =>
        (wordLaw c P Y i).restrict {w | w.length = N i}).map (fun w => (e, Y, w)) := by
  have := fun i => wordLaw_finite c hP Y i
  refine Measure.ext_of_singleton fun n => ?_
  obtain ⟨e', Y', w⟩ := n
  rw [Measure.restrict_apply (measurableSet_singleton _), Measure.smul_apply,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), smul_eq_mul]
  by_cases h : lengthsOf c (e', Y', w) = (e, Y, N)
  · have h1 : e' = e := congrArg (·.1) h
    have h2 : Y' = Y := congrArg (·.2.1) h
    have h3 : (fun i => (w i).length) = N := congrArg (·.2.2) h
    subst h1 h2 h3
    have s1 : ({(e', Y', w)} ∩ lengthsOf c ⁻¹' {(e', Y', fun i => (w i).length)} :
        Set (NuisanceStage c)) = {(e', Y', w)} :=
      inter_eq_left.2 (singleton_subset_iff.2 rfl)
    have s2 : ((fun w => (e', Y', w)) ⁻¹' {(e', Y', w)} :
        Set (Fin c.key.schema.sweeps → List S08.RawMove)) = {w} := by
      ext v; simp
    rw [s1, s2, atomic_singleton, mass_split, Measure.pi_singleton]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have s3 : ({w i} ∩ {v | v.length = (w i).length} : Set (List S08.RawMove)) = {w i} := by
      ext v; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
    rw [Measure.restrict_apply (measurableSet_singleton _), s3, atomic_singleton]
  · have s1 : ({(e', Y', w)} ∩ lengthsOf c ⁻¹' {(e, Y, N)} : Set (NuisanceStage c)) = ∅ := by
      ext v; simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; exact h
    rw [s1, measure_empty]
    symm
    by_cases h1 : e' = e ∧ Y' = Y
    · obtain ⟨rfl, rfl⟩ := h1
      have s2 : ((fun w => (e', Y', w)) ⁻¹' {(e', Y', w)} :
          Set (Fin c.key.schema.sweeps → List S08.RawMove)) = {w} := by
        ext v; simp
      obtain ⟨i, hi⟩ : ∃ i, (w i).length ≠ N i := by
        by_contra hn
        push Not at hn
        exact h (by unfold lengthsOf; simp only [hn])
      rw [s2, Measure.pi_singleton, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      have : ({w i} ∩ {w | w.length = N i} : Set (List S08.RawMove)) = ∅ := by
        ext v; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; exact hi
      rw [this, measure_empty]
    · have s2 : ((fun w => (e, Y, w)) ⁻¹' {(e', Y', w)} :
          Set (Fin c.key.schema.sweeps → List S08.RawMove)) = ∅ := by
        ext v
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hv
        exact h1 ⟨(congrArg (·.1) hv).symm, (congrArg (·.2.1) hv).symm⟩
      rw [s2, measure_empty, mul_zero]

theorem fibre_mean (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (a : BlockAtoms c) (m : ℕ)
    (h : WordTests c) (v : F07.IntVec c.key.schema.chunks × F07.IntVec c.firsts ×
      (Fin c.key.schema.sweeps → ℕ)) :
    ∫ n in lengthsOf c ⁻¹' {v}, wordTest c m P h n ∂S13.atomicLaw (nuisanceMass c P a) =
      ∫ n in lengthsOf c ⁻¹' {v}, wordTestMean c m P h n
        ∂S13.atomicLaw (nuisanceMass c P a) := by
  obtain ⟨e, Y, N⟩ := v
  have := fun i => wordLaw_finite c hP Y i
  let B : ℝ := ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else
    dampMean m P (h i) (N i) (endOf c Y i.val)
  have e2 : ∫ n in lengthsOf c ⁻¹' {(e, Y, N)}, wordTestMean c m P h n
      ∂S13.atomicLaw (nuisanceMass c P a) =
      ∫ n in lengthsOf c ⁻¹' {(e, Y, N)}, B ∂S13.atomicLaw (nuisanceMass c P a) := by
    refine setIntegral_congr_fun MeasurableSet.of_discrete fun n hn => ?_
    have h2 : n.2.1 = Y := congrArg (·.2.1) hn
    have h3 : ∀ i, (n.2.2 i).length = N i := fun i => congrFun (congrArg (·.2.2) hn) i
    simp only [wordTestMean, B, h2, h3]
  rw [e2, fibre_law c hP a e Y N, integral_smul_measure, integral_smul_measure,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  congr 1
  unfold wordTest
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i (w : List S08.RawMove) =>
    if c.sweepRetained i.val then h i nilPath else damp m P (h i) w), integral_const, smul_eq_mul,
    measureReal_def, Measure.pi_univ, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply_univ]
  by_cases hi : c.sweepRetained i.val
  · simp only [hi, ite_true, setIntegral_const, smul_eq_mul]
    rw [measureReal_def]
  · simp only [hi, ite_false]
    rw [damp_mean c hP Y i hi, mul_comm]; rfl

theorem damp_le (m : ℕ) (h : S12.SidePath →ᵇ ℝ) (x : ℝ) (hx : |x| ≤ ‖h‖) (t : ℝ) :
    |h nilPath + P1298.timeCut m t * (x - h nilPath)| ≤ ‖h‖ := by
  have h1 := P1298.timeCut_mem m t
  have h2 := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (h.norm_coe_le_norm nilPath))
  have h3 := abs_le.1 hx
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem prod_le (c : FiniteChartCode) (h : WordTests c) (x : Fin c.key.schema.sweeps → ℝ)
    (hx : ∀ i, |x i| ≤ ‖h i‖) :
    |∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then h i nilPath else x i| ≤
      ∏ i, (1 + ‖h i‖) := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · linarith [(h i).norm_coe_le_norm nilPath, Real.norm_eq_abs (h i nilPath)]
  · linarith [hx i]

theorem wordTest_le (c : FiniteChartCode) (m : ℕ) (P : ℝ) (h : WordTests c)
    (n : NuisanceStage c) : |wordTest c m P h n| ≤ ∏ i, (1 + ‖h i‖) :=
  prod_le c h _ fun i => damp_le m (h i) _ ((h i).norm_coe_le_norm _) _

theorem wordTestMean_le (c : FiniteChartCode) (m : ℕ) (P : ℝ) (h : WordTests c)
    (n : NuisanceStage c) : |wordTestMean c m P h n| ≤ ∏ i, (1 + ‖h i‖) :=
  prod_le c h _ fun i => damp_le m (h i) _ (wordMean_le _ _ _ _) _

theorem timeCut_zero (m : ℕ) {t : ℝ} (ht : t ≤ 0) : P1298.timeCut m t = 0 := by
  have : ((m : ℝ) + 1) * t - 1 ≤ 0 := by
    have : ((m : ℝ) + 1) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
    linarith
  rw [P1298.timeCut, max_eq_left ((min_le_right _ _).trans this), zero_mul]

/-- **Exact conditional means.** A weight which reads integers, discrepancies and lengths does
not distinguish the damped readings from their bridge means. -/
theorem nuisance_mean (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) (a : BlockAtoms c) (m : ℕ)
    (h : WordTests c) (F : NuisanceStage c → ℝ) (C : ℝ) (hC : ∀ n, |F n| ≤ C)
    (hF : ∀ n n', lengthsOf c n = lengthsOf c n' → F n = F n') :
    ∫ n, F n * wordTest c m P h n ∂nuisanceLaw c P a =
      ∫ n, F n * wordTestMean c m P h n ∂nuisanceLaw c P a := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0, fun _ => []))
  unfold nuisanceLaw S13.normalizeOr
  split_ifs with h0
  · rw [integral_dirac, integral_dirac]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [damp, dampMean, timeCut_zero]
  · rw [not_or] at h0
    have hfin : IsFiniteMeasure (S13.atomicLaw (nuisanceMass c P a)) :=
      ⟨lt_top_iff_ne_top.2 h0.2⟩
    rw [integral_smul_measure, integral_smul_measure]
    congr 1
    have hu : (⋃ v, lengthsOf c ⁻¹' {v}) = univ := by
      ext n; simp
    have hd : Pairwise (Function.onFun Disjoint fun v => lengthsOf c ⁻¹' {v}) := by
      intro v v' hv
      refine Disjoint.preimage _ (by simpa using hv)
    have hi : ∀ X : NuisanceStage c → ℝ, (∀ n, |X n| ≤ ∏ i, (1 + ‖h i‖)) →
        ∫ n, F n * X n ∂S13.atomicLaw (nuisanceMass c P a) =
          ∑' v, ∫ n in lengthsOf c ⁻¹' {v}, F n * X n ∂S13.atomicLaw (nuisanceMass c P a) := by
      intro X hX
      rw [← setIntegral_univ, ← hu]
      refine integral_iUnion (fun v => MeasurableSet.of_discrete) hd ?_
      refine (P1298.bdd_integrable _ (measurable_of_countable _)
        (C * ∏ i, (1 + ‖h i‖)) fun n => ?_).integrableOn
      rw [abs_mul]
      exact mul_le_mul (hC n) (hX n) (abs_nonneg _) hC0
    rw [hi _ (wordTest_le c m P h), hi _ (wordTestMean_le c m P h)]
    refine tsum_congr fun v => ?_
    by_cases hv : ∃ n, lengthsOf c n = v
    · obtain ⟨n₀, hn₀⟩ := hv
      have hc : ∀ X : NuisanceStage c → ℝ, ∫ n in lengthsOf c ⁻¹' {v}, F n * X n
          ∂S13.atomicLaw (nuisanceMass c P a) = F n₀ * ∫ n in lengthsOf c ⁻¹' {v}, X n
          ∂S13.atomicLaw (nuisanceMass c P a) := by
        intro X
        rw [← integral_const_mul]
        refine setIntegral_congr_fun MeasurableSet.of_discrete fun n hn => ?_
        have hn' : lengthsOf c n = v := hn
        simp only [hF n n₀ (hn'.trans hn₀.symm)]
      rw [hc, hc, fibre_mean c hP a m h v]
    · have : lengthsOf c ⁻¹' {v} = ∅ := by
        ext n; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun hn => hv ⟨n, hn⟩
      rw [this]; simp

end CriticalFK.P1333
