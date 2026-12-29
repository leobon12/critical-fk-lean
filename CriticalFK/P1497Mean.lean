import CriticalFK.P1431
import CriticalFK.P1497Sums

/-! Scaled mass of an event of the nuisance stage: its mean over the blocks for a large
discrepancy, and its probability under the completed reference law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1497
open I01 P1298 P1431

/-- Scaled mass of the completions in S. -/
def eventTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (S : Set (NuisanceStage c)) :
    ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c, if n ∈ S then nuisanceMass c P a n else 0

/-- Nuisance discrepancy number j is larger than R√P. -/
def largeDisc (c : FiniteChartCode) (P R : ℝ) (j : Fin c.key.schema.chunks) :
    Set (NuisanceStage c) := {n | R < |(n.1 j : ℝ) / Real.sqrt P|}

/-- All powers of P, √P and T cancel. -/
theorem powers_tail (P T S a a' b η K : ℝ) (hP : 1 ≤ P) (hT : 0 < T) (hS : 0 < S)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hη : 0 ≤ η) (hK : 0 ≤ K) (k s D r R : ℕ)
    (hD : 2 * s ≤ D) (hr : D ≤ r + R) :
    (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s *
        (η * (a' * S) ^ k * ((a * P) ^ (D - 2 * s) * (b * T) ^ s)) *
        (K * (P ^ R)⁻¹) ≤ a' ^ k * a ^ (D - 2 * s) * b ^ s * K * η := by
  have hP0 : 0 < P := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, D = 2 * s + m := ⟨D - 2 * s, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have e : (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s *
        (η * (a' * S) ^ k * ((a * P) ^ m * (b * T) ^ s)) * (K * (P ^ R)⁻¹) =
      a' ^ k * a ^ m * b ^ s * K * η * (P ^ (2 * s + m) / P ^ (r + R)) := by
    simp only [mul_pow, div_pow, pow_add, pow_mul]
    field_simp
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (div_le_one (by positivity)).2 (pow_le_pow_right₀ hP hr)

/-- The constant of the mean. -/
def tailConst (c : FiniteChartCode) (C : ℝ) : ℝ :=
  (4 * Real.exp 1 * Real.sqrt 2) ^ Fintype.card (FreeChunk c) *
    (4 * Real.exp 1) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
    (2 * Real.exp 2) ^ Fintype.card (FreeSweep c) * C ^ c.blocks

/-- Mean scaled mass of a large discrepancy, over blocks whose retained durations are long. -/
theorem tail_mean (c : FiniteChartCode) (hc : c.Separable) (δ' C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ' * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (j₀ : Fin c.key.schema.chunks) (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ a in longBlocks c δ' P, eventTotal c P a (largeDisc c P R j₀)
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      ENNReal.ofReal (tailConst c C * Real.exp (-R ^ 2 / 4)) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (n : NuisanceStage c) : ℝ≥0∞ :=
    if R < |(n.1 j₀ : ℝ) / Real.sqrt P| then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ' P,
      (if n ∈ largeDisc c P R j₀ then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if n ∈ largeDisc c P R j₀ then
        nuisanceMass c P a n else 0) = S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, largeDisc, mem_ofPred_eq]
      by_cases h3 : R < |(n.1 j₀ : ℝ) / Real.sqrt P| <;>
        by_cases h4 : n.2.1 ∈ completionFiber c a n.1 <;> simp only [h3, h4, ite_true, ite_false]
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ' C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ' P, eventTotal c P a (largeDisc c P R j₀) ∂μ ≤
      completionScale c P * ((∑' n, sh n) * κ) := by
    unfold eventTotal
    rw [lintegral_const_mul _ (measurable_of_countable _),
      lintegral_tsum fun n => (measurable_of_countable _).aemeasurable, ← ENNReal.tsum_mul_right]
    exact mul_le_mul_right (ENNReal.tsum_le_tsum h1) _
  have h3 : κ = ENNReal.ofReal (C ^ c.blocks *
      (P ^ ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
    rw [hκ, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  obtain ⟨φ, hφ, -⟩ := sweep_coordinates c
  have hD : 2 * Fintype.card (FreeSweep c) ≤ c.firsts := by
    have := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (free_tail c P hP R hR j₀) _) _).trans ?_)
  rw [h3, completionScale, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    ← mul_assoc (4 * Real.exp 1) (Real.sqrt 2)]
  exact ENNReal.ofReal_le_ofReal (powers_tail P T (Real.sqrt P) (4 * Real.exp 1)
    (4 * Real.exp 1 * Real.sqrt 2) (2 * Real.exp 2) _ (C ^ c.blocks) hP.le hT hS (by positivity)
    (by positivity) (by positivity) (Real.exp_pos _).le (by positivity) _ _ _ _ _ hD (rank_le c))

/-- An event has small conditional probability where the scaled masses are good. -/
theorem event_conditional (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (S : Set (NuisanceStage c)) (κ ε : ℝ)
    (hε : 0 < ε)
    (h1 : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n)
    (h2 : eventTotal c P a S ≤ ENNReal.ofReal (ε * κ)) :
    nuisanceLaw c P a S ≤ ENNReal.ofReal ε := by
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP a ha
  have hs0 := completionScale_ne_zero c hP
  have hst : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hsum : S13.atomicLaw (nuisanceMass c P a) S =
      ∑' n : NuisanceStage c, if n ∈ S then nuisanceMass c P a n else 0 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : n ∈ S <;> simp [hn]
  rw [he, Measure.smul_apply, smul_eq_mul, hsum]
  set T := S13.atomicLaw (nuisanceMass c P a) univ
  have hT : T = ∑' n, nuisanceMass c P a n := P309.atomicLaw_univ _
  rw [← hT] at h1
  set s := ∑' n : NuisanceStage c, if n ∈ S then nuisanceMass c P a n else 0
  have h3 : completionScale c P * s ≤ completionScale c P * (ENNReal.ofReal ε * T) := by
    calc _ ≤ ENNReal.ofReal (ε * κ) := h2
      _ = ENNReal.ofReal ε * ENNReal.ofReal κ := ENNReal.ofReal_mul hε.le
      _ ≤ ENNReal.ofReal ε * (completionScale c P * T) := mul_le_mul_right h1 _
      _ = _ := by ring
  have h4 : s ≤ ENNReal.ofReal ε * T := (ENNReal.mul_le_mul_iff_right hs0 hst).1 h3
  calc T⁻¹ * s ≤ T⁻¹ * (ENNReal.ofReal ε * T) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ε * (T⁻¹ * T) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel t0 t1, mul_one]

/-- Probability of an event of the nuisance stage under the completed reference law. -/
theorem event_reference (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (S : Set (NuisanceStage c)) (κ ε : ℝ) (hε : 0 < ε) (Q : Set (BlockAtoms c))
    (hlow : ∀ a ∈ supported c, a ∉ Q → ENNReal.ofReal κ ≤
      completionScale c P * ∑' n, nuisanceMass c P a n) :
    completedReferenceLaw c P {k | k.2 ∈ S} ≤
      (Measure.pi fun b => referenceBlockLaw c b P) Q +
        (Measure.pi fun b => referenceBlockLaw c b P)
          {a | a ∉ Q ∧ ENNReal.ofReal (ε * κ) ≤ eventTotal c P a S} + ENNReal.ofReal ε := by
  have := fun b => blockLaw_probability c b P
  have hprob := fun a => P562.nuisanceLaw_probability c P a
  have hker := S13.kernelOrZero_markov (nuisanceLaw c P) (measurable_of_countable _) hprob
  let S' : Set (RawChartKey c) := {k | k.2 ∈ S}
  have hS : MeasurableSet S' := (Set.to_countable _).measurableSet
  let W : Set (BlockAtoms c) := {a | a ∉ Q ∧ ENNReal.ofReal (ε * κ) ≤ eventTotal c P a S}
  change completedReferenceLaw c P S' ≤ _
  rw [completedReferenceLaw, Measure.compProd_apply hS]
  have hQ : MeasurableSet (Q ∪ W) := (Set.to_countable _).measurableSet
  have hbd : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P),
      S13.kernelOrZero (nuisanceLaw c P) a (Prod.mk a ⁻¹' S') ≤
        (Q ∪ W).indicator 1 a + ENNReal.ofReal ε := by
    have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
      blocks_supported c hc P hP
    filter_upwards [hsup] with a ha
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    by_cases hq : a ∈ Q ∪ W
    · rw [indicator_of_mem hq]
      have := hprob a
      exact prob_le_one.trans le_self_add
    · rw [mem_union, not_or] at hq
      refine le_trans ?_ le_add_self
      have hq2 : eventTotal c P a S < ENNReal.ofReal (ε * κ) :=
        not_le.1 fun h => hq.2 ⟨hq.1, h⟩
      exact event_conditional c hc P hP a ha S κ ε hε (hlow a ha hq.1) hq2.le
  refine (lintegral_mono_ae hbd).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hQ, lintegral_const,
    measure_univ, mul_one]
  exact add_le_add (measure_union_le _ _) le_rfl

end CriticalFK.P1497
