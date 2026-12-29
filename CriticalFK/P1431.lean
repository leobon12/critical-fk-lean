import CriticalFK.P1431Short
import CriticalFK.P1431Fibre
import CriticalFK.P1431Total

/-! `P1298.Gap6`: on average over the blocks, short nuisance durations carry little scaled mass. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1431
open I01 P1298

/-- All powers of P, √P and T cancel. -/
theorem powers_cancel (P T S a b δ K : ℝ) (hP : 1 ≤ P) (hT : 0 < T) (hS : 0 < S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (k s D r R : ℕ) (hs : 1 ≤ s)
    (hD : 2 * s ≤ D) (hr : D ≤ r + R) :
    (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s *
        ((a * S) ^ k * ((a * P) ^ (D - 2 * s) * (δ * T * (b * T) ^ (s - 1)))) *
        (K * (P ^ R)⁻¹) ≤ a ^ k * a ^ (D - 2 * s) * b ^ (s - 1) * K * δ := by
  have hP0 : 0 < P := by linarith
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, D = 2 * (s + 1) + m := ⟨D - 2 * (s + 1), by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  have e : (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ (s + 1) *
        ((a * S) ^ k * ((a * P) ^ m * (δ * T * (b * T) ^ s))) * (K * (P ^ R)⁻¹) =
      a ^ k * a ^ m * b ^ s * K * δ * (P ^ (2 * (s + 1) + m) / P ^ (r + R)) := by
    simp only [mul_pow, div_pow, pow_add, pow_mul, pow_one]
    field_simp
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (div_le_one (by positivity)).2 (pow_le_pow_right₀ hP hr)

/-- The constant of the mean. -/
def meanConst (c : FiniteChartCode) (C : ℝ) : ℝ :=
  (4 * Real.exp 1) ^ Fintype.card (FreeChunk c) *
    (4 * Real.exp 1) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
    (2 * Real.exp 2) ^ (Fintype.card (FreeSweep c) - 1) * C ^ c.blocks

/-- Mean of the short scaled mass over blocks whose retained durations are long. -/
theorem short_mean (c : FiniteChartCode) (hc : c.Separable) (δ' C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ' * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (i₀ : FreeSweep c) (δ : ℝ) (hδ : 0 < δ) :
    ∫⁻ a in longBlocks c δ' P, shortTotal c P a i₀.1 δ
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤ ENNReal.ofReal (meanConst c C * δ) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (n : NuisanceStage c) : ℝ≥0∞ :=
    if ((n.2.2 i₀.1).length : ℝ) < δ * T then freeMass c P n else 0
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ' P,
      (if ((n.2.2 i₀.1).length : ℝ) < δ * T then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if ((n.2.2 i₀.1).length : ℝ) < δ * T then
        nuisanceMass c P a n else 0) = S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ' C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ' P, shortTotal c P a i₀.1 δ ∂μ ≤
      completionScale c P * ((∑' n, sh n) * κ) := by
    unfold shortTotal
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
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (free_sum c P hP i₀ δ hδ) _) _).trans ?_)
  rw [h3, completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (powers_cancel P T (Real.sqrt P) (4 * Real.exp 1)
    (2 * Real.exp 2) δ (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity) hδ.le
    (by positivity) _ _ _ _ _ hs hD (rank_le c))

theorem Gap6_of : CriticalFK.P1298.Gap6 := by
  intro hR c hc i hi ε hε
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  set A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ' := ε / (2 * (A₀ + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C, P₀, hd⟩ := hR c hc δ' hδ'
  set A := meanConst c |C|
  have hA : 0 ≤ A := by simp only [A, meanConst]; positivity
  let δ := ε ^ 2 / (2 * (A + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, P₀, hδ, fun P hP₀ hP => ?_⟩
  have := fun b => blockLaw_probability c b P
  have hP0 : 0 < P := by linarith
  have hmean := short_mean c hc δ' |C| P (abs_nonneg C) hP (fun b o n d =>
    (hd P hP₀ hP b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) ⟨i, hi⟩ δ hδ
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal ε ≤ shortTotal c P a i δ}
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

end CriticalFK.P1431
