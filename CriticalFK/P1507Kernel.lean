import CriticalFK.P1331Nuisance

/-! P1507. A bound for one nuisance word which holds for every prescribed end point passes to the
normalized nuisance law: neither the fibre nor the other words matter. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1507
open I01 P1297

/-- The weight of a free sweep word, without its end point. -/
def freeWeight (P : ℝ) (u : List S08.RawMove) : ℝ≥0∞ :=
  S13.positiveCountMass (F05.peelingTime P) u.length * rawWordWeight u

lemma atomic_apply {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] (m : X → ℝ≥0∞)
    (S : Set X) : S13.atomicLaw m S = ∑' x, if x ∈ S then m x else 0 := by
  rw [S13.atomicLaw, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun x => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hx : x ∈ S <;> simp [hx]

lemma nuisance_split (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts)
    (u : Fin c.key.schema.sweeps → List S08.RawMove) :
    nuisanceMass c P a (e, Y, u) =
      ((∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
        ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))) *
        S13.fiberMass (completionFiber c a e) P 1 0 Y) * ∏ i, sweepWordMass c P Y i (u i) := rfl

theorem nuisance_bad (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (Bad : Set (List S08.RawMove))
    (h0 : [] ∉ Bad) (ε : ℝ≥0∞)
    (H : ∀ z : ℤ × ℤ, (∑' u, if wordEndpoint u = z ∧ u ∈ Bad then freeWeight P u else 0) ≤
      ε * ∑' u, if wordEndpoint u = z then freeWeight P u else 0) :
    nuisanceLaw c P a {n | n.2.2 i ∈ Bad} ≤ ε := by
  have key : S13.atomicLaw (nuisanceMass c P a) {n | n.2.2 i ∈ Bad} ≤
      ε * S13.atomicLaw (nuisanceMass c P a) univ := by
    rw [atomic_apply, atomic_apply, ENNReal.tsum_prod', ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e => ?_
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun Y => ?_
    simp only [mem_univ, ite_true, mem_ofPred_eq, nuisance_split]
    set G := (∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
        ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))) *
        S13.fiberMass (completionFiber c a e) P 1 0 Y
    let f : Fin c.key.schema.sweeps → List S08.RawMove → ℝ≥0∞ := fun j u =>
      if j = i ∧ u ∉ Bad then 0 else sweepWordMass c P Y j u
    have e1 : ∀ u : Fin c.key.schema.sweeps → List S08.RawMove,
        (if u i ∈ Bad then G * ∏ j, sweepWordMass c P Y j (u j) else 0) = G * ∏ j, f j (u j) := by
      intro u
      by_cases hu : u i ∈ Bad
      · rw [ite_eq_left hu]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have : ¬ (j = i ∧ u j ∉ Bad) := by rintro ⟨rfl, h⟩; exact h hu
        simp only [f, ite_eq_right this]
      · rw [ite_eq_right hu, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
        exact ite_eq_left (c := i = i ∧ u i ∉ Bad) ⟨rfl, hu⟩
    simp_rw [e1]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, P562.tsum_fin_dependent_prod f,
      P562.tsum_fin_dependent_prod (fun j u => sweepWordMass c P Y j u), mul_left_comm]
    refine mul_le_mul_right ?_ G
    have e2 : ∀ j, ∑' u, f j u ≤ (if j = i then ε else 1) * ∑' u, sweepWordMass c P Y j u := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl]
        have h1 := H (firstValue c Y (.sweepLeft j), firstValue c Y (.sweepRight j))
        refine le_trans (le_of_eq (tsum_congr fun u => ?_)) (h1.trans (le_of_eq ?_))
        · by_cases hu : u ∈ Bad
          · simp [f, hu, sweepWordMass, hi, freeWeight]
          · simp [f, hu]
        · congr 1
          exact tsum_congr fun u => by simp [sweepWordMass, hi, freeWeight]
      · rw [ite_eq_right hj, one_mul]
        exact ENNReal.tsum_le_tsum fun u => by simp [f, hj]
    refine (Finset.prod_le_prod fun j _ => e2 j).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun _ => ε)]
    simp
  unfold nuisanceLaw S13.normalizeOr
  split_ifs with hz
  · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, indicator_of_notMem (by exact h0)]
    exact zero_le
  · rw [not_or] at hz
    rw [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul_right key _).trans (le_of_eq ?_)
    rw [mul_left_comm, ENNReal.inv_mul_cancel hz.1 hz.2, mul_one]

/-- The same for the completed reference law. -/
theorem reference_bad (c : FiniteChartCode) (P : ℝ)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (Bad : Set (List S08.RawMove))
    (h0 : [] ∉ Bad) (ε : ℝ≥0∞)
    (H : ∀ z : ℤ × ℤ, (∑' u, if wordEndpoint u = z ∧ u ∈ Bad then freeWeight P u else 0) ≤
      ε * ∑' u, if wordEndpoint u = z then freeWeight P u else 0) :
    completedReferenceLaw c P {k | keyWord c k i ∈ Bad} ≤ ε := by
  have : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) :=
    fun b => I01.D7_14_actual_of S13.reference_probability c b P
  have := P562.nuisanceKernel_markov c P
  rw [completedReferenceLaw, Measure.compProd_apply (Set.to_countable _).measurableSet]
  calc _ ≤ ∫⁻ _, ε ∂(Measure.pi fun b => referenceBlockLaw c b P) := by
        refine lintegral_mono fun a => ?_
        rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
        refine le_trans (measure_mono fun n hn => ?_) (nuisance_bad c P a i hi Bad h0 ε H)
        have h1 : keyWord c (a, n) i ∈ Bad := hn
        rw [P1331.keyWord_free c _ _ hi, dite_eq_left i.isLt] at h1
        exact h1
    _ = ε := by rw [lintegral_const, measure_univ, mul_one]

end CriticalFK.P1507
