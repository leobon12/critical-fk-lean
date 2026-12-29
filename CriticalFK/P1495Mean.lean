import CriticalFK.P1495Sums
import CriticalFK.P1431Short
import CriticalFK.P1431Fibre

/-! Mean scaled mass of a set of completions, and its conditional probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1495
open I01 P1298 P1431

/-- Scaled mass of the completions in S. -/
def stageTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (S : Set (NuisanceStage c)) :
    ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c, if n ∈ S then nuisanceMass c P a n else 0

/-- The mean over blocks with long retained durations is at most a free sum. -/
theorem stage_mean (c : FiniteChartCode) (hc : c.Separable) (δ C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (S : Set (NuisanceStage c)) :
    ∫⁻ a in longBlocks c δ P, stageTotal c P a S
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      completionScale c P * ((∑' n, if n ∈ S then freeMass c P n else 0) *
        ENNReal.ofReal (C ^ c.blocks *
          (P ^ ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹)) := by
  have := fun b => blockLaw_probability c b P
  have hP0 : 0 < P := by linarith
  have h3 : (∏ b, ENNReal.ofReal
      (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹)) =
      ENNReal.ofReal (C ^ c.blocks *
        (P ^ ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h3]
  unfold stageTotal
  rw [lintegral_const_mul _ (measurable_of_countable _),
    lintegral_tsum fun n => (measurable_of_countable _).aemeasurable, ← ENNReal.tsum_mul_right]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
  let V : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
  have hV : MeasurableSet V := (Set.to_countable _).measurableSet
  have e : ∀ a : BlockAtoms c, (if n ∈ S then nuisanceMass c P a n else 0) =
      V.indicator (fun _ => if n ∈ S then freeMass c P n else 0) a := by
    intro a
    rw [nuisance_free, indicator_apply]
    simp only [V, mem_ofPred_eq]
    split_ifs <;> rfl
  rw [lintegral_congr e, lintegral_indicator_const hV, Measure.restrict_apply hV]
  refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ C P hP h n.1 n.2.1)) _
  exact fun a ha => ⟨ha.2, ha.1⟩

/-- The constant of the tail. -/
def tailConst (c : FiniteChartCode) (C : ℝ) : ℝ :=
  (4 * Real.exp 1) ^ Fintype.card (FreeChunk c) *
    (4 * Real.exp 1 * Real.sqrt 2) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
    (2 * Real.exp 2) ^ Fintype.card (FreeSweep c) * C ^ c.blocks

/-- Mean scaled mass of the completions with a large first-scale integer. -/
theorem tail_mean (c : FiniteChartCode) (hc : c.Separable) (δ C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (i : Fin c.firsts) (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ a in longBlocks c δ P, stageTotal c P a {n | R < |(n.2.1 i : ℝ) / P|}
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      ENNReal.ofReal (tailConst c C * Real.exp (-R ^ 2 / 4)) := by
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  obtain ⟨φ, hφ, -⟩ := sweep_coordinates c
  have hD : 2 * Fintype.card (FreeSweep c) ≤ c.firsts := by
    have := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  refine (stage_mean c hc δ C P hC hP h _).trans
    ((mul_le_mul_right (mul_le_mul_left (free_tail c P hP R hR i) _) _).trans ?_)
  rw [completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    ← mul_assoc (4 * Real.exp 1) (Real.sqrt 2) P]
  exact ENNReal.ofReal_le_ofReal (powers_cancel P T (Real.sqrt P) (4 * Real.exp 1)
    (4 * Real.exp 1 * Real.sqrt 2) (2 * Real.exp 2) (C ^ c.blocks) _ hP.le hT hS (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) _ _ _ _ _ hD (rank_le c))

/-- A set of completions with little scaled mass has small conditional probability. -/
theorem stage_conditional (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (S : Set (NuisanceStage c)) (κ ε : ℝ) (hε : 0 < ε)
    (h1 : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n)
    (h2 : stageTotal c P a S ≤ ENNReal.ofReal (ε * κ)) :
    nuisanceLaw c P a S ≤ ENNReal.ofReal ε := by
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP a ha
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
  have h4 : s ≤ ENNReal.ofReal ε * T :=
    (ENNReal.mul_le_mul_iff_right (completionScale_ne_zero c hP) ENNReal.ofReal_ne_top).1 h3
  calc T⁻¹ * s ≤ T⁻¹ * (ENNReal.ofReal ε * T) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ε * (T⁻¹ * T) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel t0 t1, mul_one]

/-- The same under the completed reference law, outside an exceptional set of blocks. -/
theorem reference_tail (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (S : Set (NuisanceStage c)) (κ ε : ℝ) (_hκ : 0 < κ) (hε : 0 < ε) (Q : Set (BlockAtoms c))
    (hlow : ∀ a ∈ supported c, a ∉ Q → ENNReal.ofReal κ ≤
      completionScale c P * ∑' n, nuisanceMass c P a n) :
    completedReferenceLaw c P {k | k.2 ∈ S} ≤
      (Measure.pi fun b => referenceBlockLaw c b P) Q +
        (Measure.pi fun b => referenceBlockLaw c b P)
          {a | ENNReal.ofReal (ε * κ) ≤ stageTotal c P a S} + ENNReal.ofReal ε := by
  have := fun b => blockLaw_probability c b P
  have hprob := fun a => P562.nuisanceLaw_probability c P a
  have hker := S13.kernelOrZero_markov (nuisanceLaw c P) (measurable_of_countable _) hprob
  let V : Set (RawChartKey c) := {k | k.2 ∈ S}
  have hV : MeasurableSet V := (Set.to_countable _).measurableSet
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (ε * κ) ≤ stageTotal c P a S}
  change completedReferenceLaw c P V ≤ _
  rw [completedReferenceLaw, Measure.compProd_apply hV]
  have hQ : MeasurableSet (Q ∪ W) := (Set.to_countable _).measurableSet
  have hbd : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P),
      S13.kernelOrZero (nuisanceLaw c P) a (Prod.mk a ⁻¹' V) ≤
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
      exact stage_conditional c hc P hP a ha S κ ε hε (hlow a ha hq.1) (not_le.1 hq.2).le
  refine (lintegral_mono_ae hbd).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hQ, lintegral_const,
    measure_univ, mul_one]
  exact add_le_add (measure_union_le _ _) le_rfl

end CriticalFK.P1495
