import CriticalFK.P1509Sum
import CriticalFK.P1298Positive

/-! Few lengths of a nuisance sweep have small probability under the completed reference law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1509
open I01 P1298 P1431

/-- Scaled mass of the completions whose sweep number i has its length in E. -/
def eventTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (i : Fin c.key.schema.sweeps) (E : ℕ → Prop) : ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c,
    if E (n.2.2 i).length then nuisanceMass c P a n else 0

/-- Mean of the scaled mass with a length in E over blocks whose retained durations are long. -/
theorem event_mean (c : FiniteChartCode) (hc : c.Separable) (δ' C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ' * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (i₀ : FreeSweep c) (E : ℕ → Prop) (η : ℝ) (hη : 0 < η) (hE : FewCounts E η P) :
    ∫⁻ a in longBlocks c δ' P, eventTotal c P a i₀.1 E
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤ ENNReal.ofReal (meanConst c C * η) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (n : NuisanceStage c) : ℝ≥0∞ :=
    if E (n.2.2 i₀.1).length then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ' P,
      (if E (n.2.2 i₀.1).length then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if E (n.2.2 i₀.1).length then
        nuisanceMass c P a n else 0) = S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ' C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ' P, eventTotal c P a i₀.1 E ∂μ ≤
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
  have hs : 1 ≤ Fintype.card (FreeSweep c) := Fintype.card_pos_iff.2 ⟨i₀⟩
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (free_sum c P hP i₀ E η hE) _) _).trans ?_)
  rw [h3, completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (powers_cancel P T (Real.sqrt P) (4 * Real.exp 1)
    (2 * Real.exp 2) η (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity) hη.le
    (by positivity) _ _ _ _ _ hs hD (rank_le c))

/-- On average over the blocks, few lengths carry little scaled mass: uniform in the set E. -/
theorem event_small (c : FiniteChartCode) (hc : c.Separable) (hR : RowDensity c)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ η P₀ : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P → ∀ E : ℕ → Prop, FewCounts E η P →
      (Measure.pi fun b => referenceBlockLaw c b P)
        {a | ENNReal.ofReal ε ≤ eventTotal c P a i E} ≤ ENNReal.ofReal ε := by
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  set A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ' := ε / (2 * (A₀ + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C, P₀, hd⟩ := hR δ' hδ'
  set A := meanConst c |C|
  have hA : 0 ≤ A := by simp only [A, meanConst]; positivity
  let δ := ε ^ 2 / (2 * (A + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, P₀, hδ, fun P hP₀ hP E hE => ?_⟩
  have := fun b => blockLaw_probability c b P
  have hP0 : 0 < P := by linarith
  have hmean := event_mean c hc δ' |C| P (abs_nonneg C) hP (fun b o n d =>
    (hd P hP₀ hP b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) ⟨i, hi⟩ E δ hδ hE
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal ε ≤ eventTotal c P a i E}
  have hW : MeasurableSet W := (Set.to_countable _).measurableSet
  have h1 : μ (W ∩ longBlocks c δ' P) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← Measure.restrict_apply hW]
    refine (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
      (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hmean _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hε]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hε]
    have h2 : A * δ = A / (A + 1) * (ε ^ 2 / 2) := by simp only [δ]; field_simp
    have h3 : A / (A + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [h2]
    nlinarith [sq_nonneg ε]
  have h2 : μ (longBlocks c δ' P)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    refine (short_blocks c P hP δ' hδ').trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : sweepTotal c * (2 * Real.exp 1 * δ') = A₀ / (A₀ + 1) * (ε / 2) := by
      simp only [δ', A₀]; field_simp
    have h3 : A₀ / (A₀ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [h2]
    nlinarith
  change μ W ≤ _
  calc μ W ≤ μ (W ∩ longBlocks c δ' P ∪ (longBlocks c δ' P)ᶜ) := measure_mono fun a ha => by
        by_cases h : a ∈ longBlocks c δ' P
        · exact .inl ⟨ha, h⟩
        · exact .inr h
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Completions with a length in E have small conditional probability where the scaled masses are good. -/
theorem event_conditional (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (i : Fin c.key.schema.sweeps) (E : ℕ → Prop) (κ ε : ℝ)
    (_hκ : 0 < κ) (hε : 0 < ε)
    (h1 : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n)
    (h2 : eventTotal c P a i E ≤ ENNReal.ofReal (ε * κ)) :
    nuisanceLaw c P a {n | E (n.2.2 i).length} ≤
      ENNReal.ofReal ε := by
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP a ha
  have hs0 := completionScale_ne_zero c hP
  have hst : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hsum : S13.atomicLaw (nuisanceMass c P a)
      {n | E (n.2.2 i).length} =
      ∑' n : NuisanceStage c, if E (n.2.2 i).length then
        nuisanceMass c P a n else 0 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : E (n.2.2 i).length
    · simp [hn]
    · simp [hn]
  rw [he, Measure.smul_apply, smul_eq_mul, hsum]
  set T := S13.atomicLaw (nuisanceMass c P a) univ
  have hT : T = ∑' n, nuisanceMass c P a n := P309.atomicLaw_univ _
  rw [← hT] at h1
  set s := ∑' n : NuisanceStage c, if E (n.2.2 i).length then
        nuisanceMass c P a n else 0
  have h3 : completionScale c P * s ≤ completionScale c P * (ENNReal.ofReal ε * T) := by
    calc _ ≤ ENNReal.ofReal (ε * κ) := h2
      _ = ENNReal.ofReal ε * ENNReal.ofReal κ := ENNReal.ofReal_mul hε.le
      _ ≤ ENNReal.ofReal ε * (completionScale c P * T) := mul_le_mul_right h1 _
      _ = _ := by ring
  have h4 : s ≤ ENNReal.ofReal ε * T := (ENNReal.mul_le_mul_iff_right hs0 hst).1 h3
  calc T⁻¹ * s ≤ T⁻¹ * (ENNReal.ofReal ε * T) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ε * (T⁻¹ * T) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel t0 t1, mul_one]

/-- Probability of a short nuisance sweep under the completed reference law. -/
theorem event_reference (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (i : Fin c.key.schema.sweeps) (E : ℕ → Prop) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (Q : Set (BlockAtoms c))
    (hlow : ∀ a ∈ supported c, a ∉ Q → ENNReal.ofReal κ ≤
      completionScale c P * ∑' n, nuisanceMass c P a n) :
    completedReferenceLaw c P
        {k | E (k.2.2.2 i).length} ≤
      (Measure.pi fun b => referenceBlockLaw c b P) Q +
        (Measure.pi fun b => referenceBlockLaw c b P)
          {a | ENNReal.ofReal (ε * κ) ≤ eventTotal c P a i E} + ENNReal.ofReal ε := by
  have := fun b => blockLaw_probability c b P
  have hprob := fun a => P562.nuisanceLaw_probability c P a
  have hker := S13.kernelOrZero_markov (nuisanceLaw c P) (measurable_of_countable _) hprob
  let S : Set (RawChartKey c) := {k | E (k.2.2.2 i).length}
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (ε * κ) ≤ eventTotal c P a i E}
  change completedReferenceLaw c P S ≤ _
  rw [completedReferenceLaw, Measure.compProd_apply hS]
  have hQ : MeasurableSet (Q ∪ W) := (Set.to_countable _).measurableSet
  have hbd : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P),
      S13.kernelOrZero (nuisanceLaw c P) a (Prod.mk a ⁻¹' S) ≤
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
      exact event_conditional c hc P hP a ha i E κ ε hκ hε (hlow a ha hq.1)
        (not_le.1 hq.2).le
  refine (lintegral_mono_ae hbd).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hQ, lintegral_const,
    measure_univ, mul_one]
  exact add_le_add (measure_union_le _ _) le_rfl

end CriticalFK.P1509
