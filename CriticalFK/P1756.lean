import CriticalFK.P1756Steps
import CriticalFK.P1402Plan
import CriticalFK.P1406
import CriticalFK.P1298Vanish
import CriticalFK.P873Small

/-! P1756: typical keys of the reference. The discrepancies of the retained chunks are of order √P by Chebyshev, those
of the nuisance chunks by the tubes `P1299.Gap5`, and an unbalanced step has mass at most C P^(-9/8) while a sweep
has at most C P steps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1756
open I01 S08 P966

/-- The nuisance stage has no discrepancy at a retained chunk. -/
theorem retained_zero (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) :
    nuisanceLaw c P a {n | ∃ j, c.chunkRetained j ∧ n.1 j ≠ 0} = 0 := by
  have h : S13.atomicLaw (nuisanceMass c P a) {n | ∃ j, c.chunkRetained j ∧ n.1 j ≠ 0} = 0 := by
    rw [atomic_apply]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    by_cases hn : n ∈ {n : NuisanceStage c | ∃ j, c.chunkRetained j ∧ n.1 j ≠ 0}
    · rw [indicator_of_mem hn]
      obtain ⟨j, hj, h0⟩ := hn
      have h1 : (∏ j, if c.chunkRetained j then (if n.1 j = 0 then (1 : ℝ≥0∞) else 0) else
          ENNReal.ofReal (Real.exp (-(n.1 j : ℝ) ^ 2 / (2 * P)))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_left hj, ite_eq_right h0])
      rw [nuisanceMass, h1, zero_mul, zero_mul]
    · exact indicator_of_notMem hn _
  rw [nuisanceLaw, S13.normalizeOr]
  split_ifs
  · rw [Measure.dirac_apply]
    exact indicator_of_notMem (by rintro ⟨j, -, h0⟩; exact h0 rfl) _
  · rw [Measure.smul_apply, h, smul_zero]

theorem key_retained_zero (c : FiniteChartCode) (P : ℝ) :
    completedReferenceLaw c P {k | ∃ j, c.chunkRetained j ∧ k.2.1 j ≠ 0} = 0 := by
  have := fun b => P1402.block_probability c b P
  have := P1402.nuisance_markov c P
  have hm : MeasurableSet {k : RawChartKey c | ∃ j, c.chunkRetained j ∧ k.2.1 j ≠ 0} := (Set.to_countable _).measurableSet
  rw [completedReferenceLaw, Measure.compProd_apply hm]
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
  exact retained_zero c P a

/-- An event of the first stage of one block under the whole reference. -/
theorem key_block (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks)
    (S : Set (ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)) :
    completedReferenceLaw c P {k | (k.1 b).1.1 ∈ S} = S13.firstLaw (chartReferenceRecipe c b) P S := by
  have := fun b => P1402.block_probability c b P
  have := P1402.nuisance_markov c P
  have h1 : (completedReferenceLaw c P).fst = Measure.pi fun b => referenceBlockLaw c b P := by
    rw [completedReferenceLaw, Measure.fst_compProd]
  have hm : MeasurableSet {a : BlockAtoms c | (a b).1.1 ∈ S} := (Set.to_countable _).measurableSet
  have h2 : completedReferenceLaw c P {k | (k.1 b).1.1 ∈ S} =
      (Measure.pi fun b => referenceBlockLaw c b P) {a | (a b).1.1 ∈ S} := by
    rw [← h1, Measure.fst_apply hm]; rfl
  rw [h2, ← P1298.reference_first (chartReferenceRecipe c b) P S]
  exact (measurePreserving_eval (μ := fun b => referenceBlockLaw c b P) b).measure_preimage
    (Set.to_countable {z : BlockAtom c b | z.1.1 ∈ S}).measurableSet.nullMeasurableSet

/-- Events of the words have the same mass under the plain first stage. -/
theorem first_stage (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ)
    (S : Set (ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length))
    (hS : ∀ a a', a.1 = a'.1 → a.2.1 = a'.2.1 → a ∈ S → a' ∈ S)
    (hc : referenceCemetery _ _ ∉ S) :
    S13.firstLaw (chartReferenceRecipe c b) P S ≤ stageLaw _ _ P S := by
  change S13.normalizeOr _ (S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)) S ≤ _
  rw [stageLaw, S13.normalizeOr, S13.normalizeOr, P1402.block_total]
  split_ifs
  · rw [Measure.dirac_apply]
    exact (indicator_of_notMem hc _).le.trans zero_le
  · rw [Measure.smul_apply, Measure.smul_apply, P1402.block_sees _ P S hS]

theorem disc_le (c : FiniteChartCode) (a : BlockAtoms c) (b : Fin c.blocks) (j : Fin c.key.schema.chunks) :
    |(localDiscrepancy (compiledLayout c b) (a b).1.1 j : ℝ)| ≤ ∑ i, |(rawDiscrepancy (a b).1.1 i : ℝ)| := by
  unfold localDiscrepancy
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · simp

/-- Number of all retained chunks. -/
def number (c : FiniteChartCode) : ℝ := ∑ b : Fin c.blocks, ((compiledLayout c b).chunks.length : ℝ)

/-- The four bad events cover the keys which are not typical. -/
theorem cover (c : FiniteChartCode) {P K δ : ℝ} (hP : 0 < P) (hK : K * √P ≤ P ^ (3 / 4 : ℝ) / 2)
    (hδ : number c * δ ≤ P ^ (3 / 4 : ℝ) / 2) :
    {k | ¬ KeyTypical c P k} ⊆ {k | ∃ j, c.chunkRetained j ∧ k.2.1 j ≠ 0} ∪
      ({k | ∃ i, K < |(P1299.keyPair c P k).2 i|} ∪
      ((⋃ b, ⋃ i, {k | (k.1 b).1.1 ∈ {a | δ ≤ |(rawDiscrepancy a i : ℝ)|}}) ∪
        ⋃ b, ⋃ i, {k | (k.1 b).1.1 ∈ {a | ∃ q, (a.1.2 i q).2.1 ∈ Bad (P ^ (3 / 4 : ℝ))}})) := by
  intro k hk
  by_contra hn
  simp only [mem_union, not_or, mem_iUnion, not_exists, mem_ofPred_eq, not_and, not_not, not_lt, not_le] at hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  refine hk ⟨fun j => ?_, fun b i q s runs he => ?_⟩
  · have hD : 0 ≤ P ^ (3 / 4 : ℝ) := by positivity
    have e1 : |(k.2.1 j : ℝ)| ≤ P ^ (3 / 4 : ℝ) / 2 := by
      by_cases hj : c.chunkRetained j
      · rw [h1 j hj, Int.cast_zero, abs_zero]; positivity
      · have h := h2 ⟨j, hj⟩
        have e : (P1299.keyPair c P k).2 ⟨j, hj⟩ = (k.2.1 j : ℝ) / √P := by
          simp only [P1299.keyPair, keyNuisance, j.2, ↓reduceDIte]
        rw [e, abs_div, abs_of_pos (Real.sqrt_pos.2 hP), div_le_iff₀ (Real.sqrt_pos.2 hP)] at h
        exact h.trans hK
    have e2 : |((∑ b, localDiscrepancy (compiledLayout c b) (k.1 b).1.1 j : ℤ) : ℝ)| ≤ P ^ (3 / 4 : ℝ) / 2 := by
      refine le_trans ?_ hδ
      rw [Int.cast_sum, number, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => (disc_le c k.1 b j).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ δ fun i _ => (h3 b i).le).trans ?_
      simp
    unfold keyDiscrepancy
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith)
  · by_contra h
    exact h4 b i q ⟨s, runs, he, not_le.1 h⟩

theorem ofReal_lim {f : ℝ → ℝ} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun P => ENNReal.ofReal (f P)) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal h

theorem time_le {P : ℝ} (hP : Real.exp 1 ≤ P) : F05.peelingTime P ≤ Real.pi ^ 2 / 2 * P := by
  have h0 : 0 < P := (Real.exp_pos 1).trans_le hP
  have h1 : 1 ≤ Real.log P := (Real.le_log_iff_exp_le h0).2 hP
  exact div_le_self (by positivity) h1

/-- Retained chunks. -/
theorem chunks_small (c : FiniteChartCode) : Tendsto (fun P => ∑ b, ∑ i, completedReferenceLaw c P
    {k | (k.1 b).1.1 ∈ {a | P ^ (3 / 4 : ℝ) / (2 * (number c + 1)) ≤ |(rawDiscrepancy a i : ℝ)|}}) atTop (𝓝 0) := by
  have hN : 0 ≤ number c := Finset.sum_nonneg fun _ _ => by positivity
  rw [show (0 : ℝ≥0∞) = ∑ b : Fin c.blocks, ∑ _i : Fin (compiledLayout c b).chunks.length, 0 by simp]
  refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun i _ => ?_
  set A : ℝ := 2 * (number c + 1)
  have hA : 0 < A := by positivity
  have hlim : Tendsto (fun P : ℝ => 192 * Real.exp 5 * A ^ 2 * P ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (192 * Real.exp 5 * A ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ofReal_lim hlim) (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 1] with P hP
  have hP0 : 0 < P := by linarith
  refine (key_block c P b {a | P ^ (3 / 4 : ℝ) / A ≤ |(rawDiscrepancy a i : ℝ)|}).le.trans ?_
  have hη : 0 < P ^ (-(1 / 4) : ℝ) / A := by positivity
  have e1 : P ^ (-(1 / 4) : ℝ) * P = P ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add_one hP0.ne']; norm_num
  refine (measure_mono fun a ha => ?_).trans ((P1298.first_chebyshev c b P hP i _ hη).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · change P ^ (-(1 / 4) : ℝ) / A ≤ |(rawDiscrepancy a i : ℝ)| / |P|
    rw [abs_of_pos hP0, le_div_iff₀ hP0, div_mul_eq_mul_div, e1]
    exact ha
  · have e2 : (P ^ (-(1 / 4) : ℝ)) ^ 2 * P = P ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le, ← Real.rpow_add_one hP0.ne']; norm_num
    rw [div_pow, div_mul_eq_mul_div, e2, Real.rpow_neg hP0.le]
    field_simp

/-- Retained steps. -/
theorem steps_small (c : FiniteChartCode) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ P in atTop, ∑ b, ∑ i, completedReferenceLaw c P
    {k | (k.1 b).1.1 ∈ {a | ∃ q, (a.1.2 i q).2.1 ∈ Bad (P ^ (3 / 4 : ℝ))}} < ε := by
  obtain ⟨C, hC, hb⟩ := sweep_bad
  let u : ℝ → ℝ≥0∞ := fun P =>
    ENNReal.ofReal ((P ^ (1 / 16 : ℝ) * F05.peelingTime P) * (C / ((P ^ (3 / 4 : ℝ)) ^ 2) ^ (3 / 4 : ℝ))) +
        ENNReal.ofReal (tailC * Real.exp (-P ^ (1 / 16 : ℝ) / 2))
  have hR : Tendsto (fun P : ℝ => P ^ (1 / 16 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hu1 : Tendsto (fun P : ℝ => ENNReal.ofReal
      ((P ^ (1 / 16 : ℝ) * F05.peelingTime P) * (C / ((P ^ (3 / 4 : ℝ)) ^ 2) ^ (3 / 4 : ℝ)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun P : ℝ => Real.pi ^ 2 / 2 * C * P ^ (-(1 / 16) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).const_mul (Real.pi ^ 2 / 2 * C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ofReal_lim hlim) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with P hP
    have hP0 : 0 < P := (Real.exp_pos 1).trans_le hP
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ((P ^ (3 / 4 : ℝ)) ^ 2) ^ (3 / 4 : ℝ) = P ^ (9 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le]; norm_num
    have e2 : P ^ (-(1 / 16) : ℝ) = P ^ (1 / 16 : ℝ) * P / P ^ (9 / 8 : ℝ) := by
      rw [← Real.rpow_add_one hP0.ne', ← Real.rpow_sub hP0]; norm_num
    rw [e1, e2]
    calc _ ≤ (P ^ (1 / 16 : ℝ) * (Real.pi ^ 2 / 2 * P)) * (C / P ^ (9 / 8 : ℝ)) := by gcongr; exact time_le hP
      _ = _ := by ring
  have hu2 : Tendsto (fun P : ℝ => ENNReal.ofReal (tailC * Real.exp (-P ^ (1 / 16 : ℝ) / 2))) atTop (𝓝 0) := by
    refine ofReal_lim ?_
    have h1 : Tendsto (fun P : ℝ => -P ^ (1 / 16 : ℝ) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hR).atBot_div_const (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul tailC
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hu1.add hu2
    rw [add_zero] at h
    exact h
  have hsum : Tendsto (fun P => ∑ b : Fin c.blocks, ∑ _i : Fin (compiledLayout c b).sweeps.length, u P) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin c.blocks)) fun b _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin (compiledLayout c b).sweeps.length)) fun _ _ => hu
  filter_upwards [(tendsto_order.1 hsum).2 ε hε, eventually_gt_atTop 1,
    P873.peelingTime_atTop.eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually_ge_atTop 4] with P h1 hP hT hD
  refine lt_of_le_of_lt (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => ?_) h1
  refine (key_block c P b {a | ∃ q, (a.1.2 i q).2.1 ∈ Bad (P ^ (3 / 4 : ℝ))}).le.trans ?_
  refine (first_stage c b P _ (fun a a' h _ ha => ?_) ?_).trans
    (hb _ hD _ _ P (P ^ (1 / 16 : ℝ)) hP hT (by positivity) i)
  · obtain ⟨a1, a2⟩ := a
    obtain ⟨a1', a2'⟩ := a'
    cases h; exact ha
  · rintro ⟨q, -⟩; exact Fin.elim0 q

/-- Nuisance chunks. -/
theorem nuisance_small (c : FiniteChartCode) (hc : c.Separable) (P : ℕ → ℝ) (h0 : ∀ j, 0 < P j) (hP : Tendsto P atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∃ K > 0, ∀ᶠ j in atTop, completedReferenceLaw c (P j)
      {k | ∃ i, K < |(P1299.keyPair c (P j) k).2 i|} ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK, h⟩ := P1406.Gap5_of c hc P h0 hP ε hε
  exact ⟨K, hK, h.mono fun j hj => (measure_mono (by rintro k ⟨i, hi⟩; exact ⟨i, Or.inl hi⟩)).trans hj⟩

/-- **Typical keys of the reference.** -/
theorem Gap6_of : CriticalFK.P1402.Gap6 := by
  intro c hc _ P hP hlim
  unfold P1402.Usual
  have hprob := fun j => P1402.reference_probability c (P j)
  suffices h : Tendsto (fun j => completedReferenceLaw c (P j) {k | ¬ KeyTypical c (P j) k}) atTop (𝓝 0) by
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hP0 : ∀ j, 0 < P j := fun j => by linarith [hP j]
  have hN : 0 ≤ number c := Finset.sum_nonneg fun _ _ => by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ + (ENNReal.ofReal δ + ENNReal.ofReal δ) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | ht
    · exact ⟨1, one_pos, le_top⟩
    · have h1 := ENNReal.toReal_pos hε.ne' ht
      refine ⟨ε.toReal / 3, by positivity, ?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_le_iff_le_toReal ht).2 (by linarith)
  have hδ' := ENNReal.ofReal_pos.2 hδ
  obtain ⟨K, hK, h1⟩ := nuisance_small c hc P hP0 hlim hδ
  filter_upwards [h1, hlim.eventually ((tendsto_order.1 (chunks_small c)).2 _ hδ'), hlim.eventually (steps_small c hδ'),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp hlim).eventually_ge_atTop (2 * K)] with j g1 g2 g3 g4
  have hK' : K * √(P j) ≤ P j ^ (3 / 4 : ℝ) / 2 := by
    have e : P j ^ (3 / 4 : ℝ) = P j ^ (1 / 4 : ℝ) * √(P j) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hP0 j)]; norm_num
    have g5 : 2 * K ≤ P j ^ (1 / 4 : ℝ) := g4
    rw [e]
    nlinarith [Real.sqrt_nonneg (P j)]
  have hδ2 : number c * (P j ^ (3 / 4 : ℝ) / (2 * (number c + 1))) ≤ P j ^ (3 / 4 : ℝ) / 2 := by
    have := Real.rpow_nonneg (hP0 j).le (3 / 4)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine (measure_mono (cover c (hP0 j) hK' hδ2)).trans ((measure_union_le _ _).trans ?_)
  rw [key_retained_zero, zero_add]
  refine le_trans ((measure_union_le _ _).trans (add_le_add g1 ((measure_union_le _ _).trans (add_le_add ?_ ?_)))) hδε
  · exact ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ => measure_iUnion_fintype_le _ _)).trans g2.le
  · exact ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ => measure_iUnion_fintype_le _ _)).trans g3.le

#print axioms Gap6_of

end CriticalFK.P1756
