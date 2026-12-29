import CriticalFK.P1406Bad
import CriticalFK.P1406Rows
import CriticalFK.P1299Plan
import CriticalFK.P1298Lower
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1428Main
import CriticalFK.P1429
import CriticalFK.P1430Density
import CriticalFK.P1431

/-! `P1299.Gap5`: tubes of the completed reference law. The normalizer of the nuisance stage is
bounded below on blocks of order P; the mass of the bad stages is summed freely over the blocks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1406
open I01 P1298 P1431 P1299

/-- All powers of P, √P and T cancel. -/
theorem powers (P T S a b K : ℝ) (hP : 1 ≤ P) (hT : 0 < T) (hS : 0 < S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (k s D r R : ℕ) (hD : 2 * s ≤ D) (hr : D ≤ r + R) :
    (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s *
        ((a * S) ^ k * ((a * P) ^ (D - 2 * s) * (b * T) ^ s)) * (K * (P ^ R)⁻¹) ≤
      a ^ k * a ^ (D - 2 * s) * b ^ s * K := by
  have hP0 : 0 < P := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, D = 2 * s + m := ⟨D - 2 * s, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have e : (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s *
        ((a * S) ^ k * ((a * P) ^ m * (b * T) ^ s)) * (K * (P ^ R)⁻¹) =
      a ^ k * a ^ m * b ^ s * K * (P ^ (2 * s + m) / P ^ (r + R)) := by
    simp only [mul_pow, div_pow, pow_add, pow_mul]
    field_simp
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (div_le_one (by positivity)).2 (pow_le_pow_right₀ hP hr)

def sizeConst (c : FiniteChartCode) (C : ℝ) : ℝ :=
  (4 * Real.exp 1) ^ Fintype.card (FreeChunk c) *
    (4 * Real.exp 1) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
    (2 * Real.exp 2) ^ Fintype.card (FreeSweep c) * C ^ c.blocks

/-- Scaled mass of the bad stages over given blocks. -/
def badTotal (c : FiniteChartCode) (K P : ℝ) (a : BlockAtoms c) : ℝ≥0∞ :=
  completionScale c P * ∑' n, if n ∈ badStage c K P then nuisanceMass c P a n else 0

/-- Mean of the bad mass over blocks whose retained durations are long. -/
theorem bad_mean (c : FiniteChartCode) (hc : c.Separable) (δ C K P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (hK : 1 ≤ K) (hKP : K ≤ Real.sqrt P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j)) :
    ∫⁻ a in longBlocks c δ P, badTotal c K P a ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      ENNReal.ofReal (Fintype.card (Nuis c) * (6 / K) * sizeConst c C) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hK0 : 0 < K := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (n : NuisanceStage c) : ℝ≥0∞ := if n ∈ badStage c K P then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ P,
      (if n ∈ badStage c K P then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if n ∈ badStage c K P then nuisanceMass c P a n else 0) =
        S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ P, badTotal c K P a ∂μ ≤
      completionScale c P * ((∑' n, sh n) * κ) := by
    unfold badTotal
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
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (bad_free_sum c hK hP hKP) _) _).trans ?_)
  rw [mul_assoc, mul_left_comm]
  exact (mul_le_mul_right h4 _).trans (le_of_eq (ENNReal.ofReal_mul (by positivity)).symm)

/-- Conditional probability of the bad stages, where the normalizer is bounded below. -/
theorem law_bad (c : FiniteChartCode) (K P κ : ℝ) (hP : 1 < P) (hκ : 0 < κ) (a : BlockAtoms c)
    (h : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n) :
    nuisanceLaw c P a (badStage c K P) ≤ ENNReal.ofReal κ⁻¹ * badTotal c K P a := by
  set M := S13.atomicLaw (nuisanceMass c P a)
  have htop : M univ ≠ ∞ := (P562.nuisanceMass_total_lt_top raw_law c P hP a).ne
  rw [← P309.atomicLaw_univ] at h
  have h0 : M univ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm h zero_le)) (not_le.2 hκ)
  have hS : M (badStage c K P) =
      ∑' n, if n ∈ badStage c K P then nuisanceMass c P a n else 0 := by
    change S13.atomicLaw _ _ = _
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : n ∈ badStage c K P
    · rw [indicator_of_mem hn, ite_eq_left hn, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hn, ite_eq_right hn, mul_zero]
  have h1 : 1 ≤ ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← ENNReal.ofReal_mul (inv_pos.2 hκ).le, inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
  change S13.normalizeOr _ M _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul,
    badTotal, ← hS]
  calc (M univ)⁻¹ * M (badStage c K P) = (M univ)⁻¹ * 1 * M (badStage c K P) := by rw [mul_one]
    _ ≤ (M univ)⁻¹ * (ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ)) *
        M (badStage c K P) := by gcongr
    _ = ENNReal.ofReal κ⁻¹ * (completionScale c P * M (badStage c K P)) *
        ((M univ)⁻¹ * M univ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- The set of `P1299.Gap5` reads the nuisance stage only. -/
theorem bad_subset (c : FiniteChartCode) (K P : ℝ) : {k : RawChartKey c | ∃ i,
      K < |(keyPair c P k).2 i| ∨ |chunkScale c (keyPair c P k).1 i| < K⁻¹ ∨
        K < |chunkScale c (keyPair c P k).1 i|} ⊆ Prod.snd ⁻¹' badStage c K P := by
  rintro k ⟨i, h⟩
  have e1 : (keyPair c P k).2 i = (k.2.1 i.1 : ℝ) / Real.sqrt P := by
    simp only [keyPair, keyNuisance, i.1.2, ↓reduceDIte]
  have e2 : chunkScale c (keyPair c P k).1 i = (k.2.2.1 (outerAt c i) : ℝ) / P := by
    have hlt : c.key.schema.first.idxOf (.outer i.1.val) < c.firsts := (outerAt c i).2
    simp only [chunkScale, keyPair, keyScales, dite_eq_left hlt]; rfl
  rw [e1, e2] at h
  rcases h with h | h
  · exact ⟨i, Or.inl ⟨Or.inr h, h⟩⟩
  · exact ⟨i, Or.inr h⟩

theorem Gap5_of : CriticalFK.P1299.Gap5 := by
  intro c hc P _ hP ε hε
  have hη : 0 < ε / 4 := by positivity
  set η := ε / 4
  obtain ⟨B, P₁, hrows⟩ := rows_tight c hc η hη
  obtain ⟨κ, P₂, hκ, hlow⟩ := lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of
    P1428.Gap3_of c hc) B
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  let δ := η / (sweepTotal c * (2 * Real.exp 1) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨C, P₃, hd⟩ := P1430.Gap5_of P1427.Gap2_of c hc δ hδ
  let M := Fintype.card (Nuis c) * 6 * sizeConst c |C|
  have hM : 0 ≤ M := by simp only [M, sizeConst]; positivity
  let K := max 1 (M / (κ * η))
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hdisc := hP.eventually ((tendsto_order.1 (discrepancy_vanishes c κ hκ)).2 _
    (ENNReal.ofReal_pos.2 hη))
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hdisc, hP.eventually_ge_atTop (max (max P₁ P₂) P₃), hP.eventually_gt_atTop 1,
    hP.eventually_ge_atTop (K ^ 2)] with j hj1 hj2 hj3 hj4
  set p := P j
  have hKP : K ≤ Real.sqrt p := Real.le_sqrt_of_sq_le hj4
  have hp0 : 0 < p := by linarith
  have := fun b => blockLaw_probability c b p
  have := P562.nuisanceKernel_markov c p
  refine (measure_mono (bad_subset c K p)).trans ?_
  have hm : MeasurableSet (Prod.snd ⁻¹' badStage c K p : Set (RawChartKey c)) :=
    (Set.to_countable _).measurableSet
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
      (Prod.mk a ⁻¹' (Prod.snd ⁻¹' badStage c K p)) ≤
      (longBlocks c δ p).indicator (fun a => ENNReal.ofReal κ⁻¹ * badTotal c K p a) a +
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
      refine le_trans (law_bad c K p κ hj3 hκ a (hlow p
        (((le_max_right _ _).trans (le_max_left _ _)).trans hj2) hj3 a g3 (fun b i => ?_)
        (not_le.1 g2).le)) le_self_add
      by_contra hn
      exact g1 ⟨b, i, not_le.1 hn⟩
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (measurable_of_countable _), lintegral_indicator (hmeas _),
    lintegral_indicator_const (hmeas _), one_mul, lintegral_const_mul _ (measurable_of_countable _)]
  have hmean := bad_mean c hc δ |C| K p (abs_nonneg C) hj3 hK hKP fun b o n d =>
    (hd p ((le_max_right _ _).trans hj2) hj3 b o n d).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)
  have hfin : ENNReal.ofReal κ⁻¹ * ENNReal.ofReal
      (Fintype.card (Nuis c) * (6 / K) * sizeConst c |C|) ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hκ).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : κ⁻¹ * (Fintype.card (Nuis c) * (6 / K) * sizeConst c |C|) = M / (κ * K) := by
      simp only [M]; field_simp
    have h1 : M ≤ K * (κ * η) := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  refine (add_le_add ((mul_le_mul_right hmean _).trans hfin) hU).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hη.le (by positivity)]
  congr 1; simp only [η]; ring

#print axioms Gap5_of

end CriticalFK.P1406
