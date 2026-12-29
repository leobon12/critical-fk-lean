import CriticalFK.P1406
import CriticalFK.P1298Support

/-! P1955: a set of nuisance stages with a small part of the free mass has small mass under the completed reference
(the argument of `P1406.Gap5_of`, for any set of stages). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1955
open I01 P1431 P1406 P1298

/-- Scaled mass of the stages of B over given blocks. -/
def total (c : FiniteChartCode) (B : Set (NuisanceStage c)) (P : ℝ) (a : BlockAtoms c) : ℝ≥0∞ :=
  completionScale c P * ∑' n, if n ∈ B then nuisanceMass c P a n else 0

theorem mean_le (c : FiniteChartCode) (hc : c.Separable) (B : Set (NuisanceStage c)) (δ C P : ℝ) (θ : ℝ≥0∞)
    (hC : 0 ≤ C) (hP : 1 < P)
    (hB : ∑' n : NuisanceStage c, (if n ∈ B then freeMass c P n else 0) ≤ θ * freeSize c P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j)) :
    ∫⁻ a in longBlocks c δ P, total c B P a ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      θ * ENNReal.ofReal (sizeConst c C) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (n : NuisanceStage c) : ℝ≥0∞ := if n ∈ B then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ P,
      (if n ∈ B then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if n ∈ B then nuisanceMass c P a n else 0) =
        S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ P, total c B P a ∂μ ≤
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
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left hB _) _).trans ?_)
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_right h4 _

/-- Conditional probability of B, where the normalizer is bounded below. -/
theorem law_le (c : FiniteChartCode) (B : Set (NuisanceStage c)) (P κ : ℝ) (hP : 1 < P) (hκ : 0 < κ)
    (a : BlockAtoms c) (h : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n) :
    nuisanceLaw c P a B ≤ ENNReal.ofReal κ⁻¹ * total c B P a := by
  set M := S13.atomicLaw (nuisanceMass c P a)
  have htop : M univ ≠ ∞ := (P562.nuisanceMass_total_lt_top raw_law c P hP a).ne
  rw [← P309.atomicLaw_univ] at h
  have h0 : M univ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm h zero_le)) (not_le.2 hκ)
  have hS : M B = ∑' n, if n ∈ B then nuisanceMass c P a n else 0 := by
    change S13.atomicLaw _ _ = _
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : n ∈ B
    · rw [indicator_of_mem hn, ite_eq_left hn, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hn, ite_eq_right hn, mul_zero]
  have h1 : 1 ≤ ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← ENNReal.ofReal_mul (inv_pos.2 hκ).le, inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
  change S13.normalizeOr _ M _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul,
    total, ← hS]
  calc (M univ)⁻¹ * M B = (M univ)⁻¹ * 1 * M B := by rw [mul_one]
    _ ≤ (M univ)⁻¹ * (ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ)) * M B := by gcongr
    _ = ENNReal.ofReal κ⁻¹ * (completionScale c P * M B) * ((M univ)⁻¹ * M univ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- **Small free mass gives small reference mass.** The part θ depends on ε only, not on the set and the scale. -/
theorem reference_small (c : FiniteChartCode) (hc : c.Separable) (ε : ℝ) (hε : 0 < ε) :
    ∃ θ > 0, ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ B : Set (NuisanceStage c),
      ∑' n : NuisanceStage c, (if n ∈ B then freeMass c P n else 0) ≤ ENNReal.ofReal θ * freeSize c P →
        completedReferenceLaw c P (Prod.snd ⁻¹' B) ≤ ENNReal.ofReal ε := by
  have hη : 0 < ε / 4 := by positivity
  set η := ε / 4
  obtain ⟨R, P₁, hrows⟩ := rows_tight c hc η hη
  obtain ⟨κ, P₂, hκ, hlow⟩ := lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of
    P1428.Gap3_of c hc) R
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  let δ := η / (sweepTotal c * (2 * Real.exp 1) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨C, P₃, hd⟩ := P1430.Gap5_of P1427.Gap2_of c hc δ hδ
  have hM : 0 ≤ sizeConst c |C| := by simp only [sizeConst]; positivity
  let θ := κ * η / (sizeConst c |C| + 1)
  have hθ : 0 < θ := by positivity
  obtain ⟨P₄, hdisc⟩ := eventually_atTop.1 ((tendsto_order.1 (discrepancy_vanishes c κ hκ)).2 _
    (ENNReal.ofReal_pos.2 hη))
  refine ⟨θ, hθ, max (max P₁ P₂) (max P₃ P₄), fun p hp hp1 B hB => ?_⟩
  have g1 : P₁ ≤ p := ((le_max_left _ _).trans (le_max_left _ _)).trans hp
  have g2 : P₂ ≤ p := ((le_max_right _ _).trans (le_max_left _ _)).trans hp
  have g3 : P₃ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have g4 : P₄ ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hp0 : 0 < p := by linarith
  have := fun b => blockLaw_probability c b p
  have := P562.nuisanceKernel_markov c p
  have hm : MeasurableSet (Prod.snd ⁻¹' B : Set (RawChartKey c)) := (Set.to_countable _).measurableSet
  rw [completedReferenceLaw, Measure.compProd_apply hm]
  set μ := Measure.pi fun b => referenceBlockLaw c b p
  let G₁ : Set (BlockAtoms c) := {a | ∃ b i, R < |rowsOf c p a b i|}
  let G₂ : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c p a}
  let U : Set (BlockAtoms c) := (longBlocks c δ p)ᶜ ∪ (G₁ ∪ (G₂ ∪ (supported c)ᶜ))
  have hmeas : ∀ S : Set (BlockAtoms c), MeasurableSet S := fun S => (Set.to_countable _).measurableSet
  have hU : μ U ≤ ENNReal.ofReal (3 * η) := by
    have u1 : μ (longBlocks c δ p)ᶜ ≤ ENNReal.ofReal η := by
      refine (short_blocks c p hp1 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
      have e : sweepTotal c * (2 * Real.exp 1 * δ) = sweepTotal c * (2 * Real.exp 1) /
          (sweepTotal c * (2 * Real.exp 1) + 1) * η := by simp only [δ]; field_simp
      rw [e]
      exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))
    have u2 : μ G₁ ≤ ENNReal.ofReal η := hrows p g1 hp1
    have u3 : μ (supported c)ᶜ = 0 := blocks_supported c hc p hp1
    refine (measure_union_le _ _).trans ((add_le_add u1 ((measure_union_le _ _).trans
      (add_le_add u2 ((measure_union_le _ _).trans (add_le_add (hdisc p g4).le u3.le))))).trans
        (le_of_eq ?_))
    rw [add_zero, ← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
    congr 1; ring
  have hpt : ∀ a, S13.kernelOrZero (nuisanceLaw c p) a (Prod.mk a ⁻¹' (Prod.snd ⁻¹' B)) ≤
      (longBlocks c δ p).indicator (fun a => ENNReal.ofReal κ⁻¹ * total c B p a) a +
        U.indicator (fun _ => 1) a := by
    intro a
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    by_cases ha : a ∈ U
    · rw [indicator_of_mem ha]
      have := P562.nuisanceLaw_probability c p a
      exact prob_le_one.trans le_add_self
    · simp only [U, mem_union, mem_compl_iff, not_or, not_not] at ha
      obtain ⟨g0, g1, g2', g3⟩ := ha
      rw [indicator_of_mem g0]
      refine le_trans (law_le c B p κ hp1 hκ a (hlow p g2 hp1 a g3 (fun b i => ?_)
        (not_le.1 g2').le)) le_self_add
      by_contra hn
      exact g1 ⟨b, i, not_le.1 hn⟩
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (measurable_of_countable _), lintegral_indicator (hmeas _),
    lintegral_indicator_const (hmeas _), one_mul, lintegral_const_mul _ (measurable_of_countable _)]
  have hmean := mean_le c hc B δ |C| p (ENNReal.ofReal θ) (abs_nonneg C) hp1 hB fun b o n d =>
    (hd p g3 hp1 b o n d).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)
  have hfin : ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal θ * ENNReal.ofReal (sizeConst c |C|)) ≤
      ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (inv_pos.2 hκ).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : κ⁻¹ * (θ * sizeConst c |C|) = η * (sizeConst c |C| / (sizeConst c |C| + 1)) := by
      simp only [θ]; field_simp
    rw [e]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))
  refine (add_le_add ((mul_le_mul_right hmean _).trans hfin) hU).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hη.le (by positivity)]
  congr 1; simp only [η]; ring

end CriticalFK.P1955
