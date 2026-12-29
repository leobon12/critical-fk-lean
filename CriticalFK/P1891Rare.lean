import CriticalFK.P1406
import CriticalFK.P1891Free

/-! P1891: the completed reference law gives small mass to every set of nuisance stages whose free mass is
small. The first three statements copy `P1406.badTotal`, `P1406.bad_mean`, `P1406.law_bad` with an arbitrary set. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1891
open I01 P1298 P1431 P1299 P1406

/-- Scaled mass of the stages of `A` over given blocks. -/
def total (c : FiniteChartCode) (A : Set (NuisanceStage c)) (P : ℝ) (a : BlockAtoms c) : ℝ≥0∞ :=
  completionScale c P * ∑' n, if n ∈ A then nuisanceMass c P a n else 0

/-- Mean of the mass of `A` over blocks whose retained durations are long. -/
theorem mean_le (c : FiniteChartCode) (hc : c.Separable) (A : Set (NuisanceStage c)) (δ C σ P : ℝ) (hC : 0 ≤ C)
    (hP : 1 < P) (hσ : 0 ≤ σ)
    (hA : ∑' n : NuisanceStage c, (if n ∈ A then freeMass c P n else 0) ≤ ENNReal.ofReal σ * freeSize c P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j)) :
    ∫⁻ a in longBlocks c δ P, total c A P a ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      ENNReal.ofReal (σ * sizeConst c C) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (n : NuisanceStage c) : ℝ≥0∞ := if n ∈ A then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ P,
      (if n ∈ A then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if n ∈ A then nuisanceMass c P a n else 0) =
        S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ P, total c A P a ∂μ ≤
      completionScale c P * ((∑' n, sh n) * κ) := by
    unfold total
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
  have h4 : completionScale c P * (freeSize c P * κ) ≤ ENNReal.ofReal (sizeConst c C) := by
    rw [h3, completionScale, freeSize, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (powers P T (Real.sqrt P) (4 * Real.exp 1)
      (2 * Real.exp 2) (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity)
      (by positivity) _ _ _ _ _ hD (rank_le c))
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (hA) _) _).trans ?_)
  rw [mul_assoc, mul_left_comm]
  exact (mul_le_mul_right h4 _).trans (le_of_eq (ENNReal.ofReal_mul (by positivity)).symm)

/-- Conditional probability of `A`, where the normalizer is bounded below. -/
theorem law_le (c : FiniteChartCode) (A : Set (NuisanceStage c)) (P κ : ℝ) (hP : 1 < P) (hκ : 0 < κ) (a : BlockAtoms c)
    (h : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n) :
    nuisanceLaw c P a (A) ≤ ENNReal.ofReal κ⁻¹ * total c A P a := by
  set M := S13.atomicLaw (nuisanceMass c P a)
  have htop : M univ ≠ ∞ := (P562.nuisanceMass_total_lt_top raw_law c P hP a).ne
  rw [← P309.atomicLaw_univ] at h
  have h0 : M univ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm h zero_le)) (not_le.2 hκ)
  have hS : M (A) =
      ∑' n, if n ∈ A then nuisanceMass c P a n else 0 := by
    change S13.atomicLaw _ _ = _
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : n ∈ A
    · rw [indicator_of_mem hn, ite_eq_left hn, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hn, ite_eq_right hn, mul_zero]
  have h1 : 1 ≤ ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← ENNReal.ofReal_mul (inv_pos.2 hκ).le, inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
  change S13.normalizeOr _ M _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul,
    total, ← hS]
  calc (M univ)⁻¹ * M (A) = (M univ)⁻¹ * 1 * M (A) := by rw [mul_one]
    _ ≤ (M univ)⁻¹ * (ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ)) *
        M (A) := by gcongr
    _ = ENNReal.ofReal κ⁻¹ * (completionScale c P * M (A)) *
        ((M univ)⁻¹ * M univ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- SETS OF SMALL FREE MASS ARE RARE: uniformly over all sets of stages, at all large scales. -/
theorem small_of_free (c : FiniteChartCode) (hc : c.Separable) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in atTop, ∀ (A : Set (NuisanceStage c)) (σ : ℝ), 0 ≤ σ →
      ∑' n : NuisanceStage c, (if n ∈ A then freeMass c p n else 0) ≤ ENNReal.ofReal σ * freeSize c p →
      completedReferenceLaw c p (Prod.snd ⁻¹' A) ≤ ENNReal.ofReal (ε + M * σ) := by
  have hη : 0 < ε / 3 := by positivity
  set η := ε / 3 with hηdef
  obtain ⟨B, P₁, hrows⟩ := rows_tight c hc η hη
  obtain ⟨κ, P₂, hκ, hlow⟩ := lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of
    P1428.Gap3_of c hc) B
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  let δ := η / (sweepTotal c * (2 * Real.exp 1) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨C, P₃, hd⟩ := P1430.Gap5_of P1427.Gap2_of c hc δ hδ
  have hsz : 0 ≤ sizeConst c |C| := by simp only [sizeConst]; positivity
  refine ⟨κ⁻¹ * sizeConst c |C| + 1, by positivity, ?_⟩
  filter_upwards [(tendsto_order.1 (discrepancy_vanishes c κ hκ)).2 _ (ENNReal.ofReal_pos.2 hη),
    eventually_ge_atTop (max (max P₁ P₂) P₃), eventually_gt_atTop 1] with p hj1 hj2 hj3 A σ hσ hA
  have hp0 : 0 < p := by linarith
  have := fun b => blockLaw_probability c b p
  have := P562.nuisanceKernel_markov c p
  have hm : MeasurableSet (Prod.snd ⁻¹' A : Set (RawChartKey c)) := (Set.to_countable _).measurableSet
  rw [completedReferenceLaw, Measure.compProd_apply hm]
  set μ := Measure.pi fun b => referenceBlockLaw c b p
  let G₁ : Set (BlockAtoms c) := {a | ∃ b i, B < |rowsOf c p a b i|}
  let G₂ : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c p a}
  let U : Set (BlockAtoms c) := (longBlocks c δ p)ᶜ ∪ (G₁ ∪ (G₂ ∪ (supported c)ᶜ))
  have hmeas : ∀ S : Set (BlockAtoms c), MeasurableSet S := fun S => (Set.to_countable _).measurableSet
  have hU : μ U ≤ ENNReal.ofReal (3 * η) := by
    have u1 : μ (longBlocks c δ p)ᶜ ≤ ENNReal.ofReal η := by
      refine (short_blocks c p hj3 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
      have e : sweepTotal c * (2 * Real.exp 1 * δ) = sweepTotal c * (2 * Real.exp 1) /
          (sweepTotal c * (2 * Real.exp 1) + 1) * η := by simp only [δ]; field_simp
      rw [e]
      exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))
    have u2 : μ G₁ ≤ ENNReal.ofReal η :=
      hrows p (((le_max_left _ _).trans (le_max_left _ _)).trans hj2) hj3
    have u3 : μ (supported c)ᶜ = 0 := blocks_supported c hc p hj3
    refine (measure_union_le _ _).trans ((add_le_add u1 ((measure_union_le _ _).trans
      (add_le_add u2 ((measure_union_le _ _).trans (add_le_add hj1.le u3.le))))).trans (le_of_eq ?_))
    rw [add_zero, ← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
    congr 1; ring
  have hpt : ∀ a, S13.kernelOrZero (nuisanceLaw c p) a
      (Prod.mk a ⁻¹' (Prod.snd ⁻¹' A)) ≤
      (longBlocks c δ p).indicator (fun a => ENNReal.ofReal κ⁻¹ * total c A p a) a +
        U.indicator (fun _ => 1) a := by
    intro a
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    by_cases ha : a ∈ U
    · rw [indicator_of_mem ha]
      have := P562.nuisanceLaw_probability c p a
      exact prob_le_one.trans le_add_self
    · simp only [U, mem_union, mem_compl_iff, not_or, not_not] at ha
      obtain ⟨g0, g1, g2, g3⟩ := ha
      rw [indicator_of_mem g0]
      refine le_trans (law_le c A p κ hj3 hκ a (hlow p
        (((le_max_right _ _).trans (le_max_left _ _)).trans hj2) hj3 a g3 (fun b i => ?_)
        (not_le.1 g2).le)) le_self_add
      by_contra hn
      exact g1 ⟨b, i, not_le.1 hn⟩
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (measurable_of_countable _), lintegral_indicator (hmeas _),
    lintegral_indicator_const (hmeas _), one_mul, lintegral_const_mul _ (measurable_of_countable _)]
  have hmean := mean_le c hc A δ |C| σ p (abs_nonneg C) hj3 hσ hA fun b o n d =>
    (hd p ((le_max_right _ _).trans hj2) hj3 b o n d).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)
  refine (add_le_add (mul_le_mul_right hmean _) hU).trans ?_
  rw [← ENNReal.ofReal_mul (inv_pos.2 hκ).le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : 3 * η = ε := by simp only [hηdef]; ring
  rw [e]
  nlinarith

end CriticalFK.P1891
