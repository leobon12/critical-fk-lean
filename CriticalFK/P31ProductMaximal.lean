import CriticalFK.P31PoissonExponential

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

/-- The elementary maximal inequality for independent nonnegative factors
whose expectations are at least one. No conditional expectations are needed. -/
theorem product_maximal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ≥0∞}
    (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (h1 : ∀ i, 1 ≤ ∫⁻ ω, Y i ω ∂P) (a : ℝ≥0∞) (K : ℕ) :
    a * P {ω | ∃ k ≤ K, a ≤ ∏ i ∈ Finset.range k, Y i ω} ≤
      ∫⁻ ω, ∏ i ∈ Finset.range K, Y i ω ∂P := by
  classical
  let S : ℕ → Ω → ℝ≥0∞ := fun k ω => ∏ i ∈ Finset.range k, Y i ω
  have hSm : ∀ k, Measurable (S k) := fun k => Finset.measurable_prod _ fun i _ => hY i
  let E : ℕ → Set Ω := fun k => {ω | a ≤ S k ω ∧ ∀ j < k, S j ω < a}
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    have hp : MeasurableSet {ω | ∀ j < k, S j ω < a} := by
      simp only [setOf_forall]
      exact .iInter fun j => .iInter fun _ => measurableSet_lt (hSm j) measurable_const
    exact (measurableSet_le measurable_const (hSm k)).inter hp
  have hsub : {ω | ∃ k ≤ K, a ≤ S k ω} ⊆ ⋃ k ∈ Finset.range (K + 1), E k := by
    rintro ω ⟨k, hk, h⟩
    have hex : ∃ k, a ≤ S k ω := ⟨k, h⟩
    exact mem_biUnion
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.find_min' hex h).trans hk)))
      ⟨Nat.find_spec hex, fun j hj => not_le.mp (Nat.find_min hex hj)⟩
  have hd : Set.PairwiseDisjoint (↑(Finset.range (K + 1))) E := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun ω hi hj => ?_
    rcases hij.lt_or_gt with h | h
    · exact (hj.2 i h).not_ge hi.1
    · exact (hi.2 j h).not_ge hj.1
  have key : ∀ k ∈ Finset.range (K + 1), a * P (E k) ≤ ∫⁻ ω in E k, S K ω ∂P := by
    intro k hk
    have hkK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let V : Ω → (Finset.range k → ℝ≥0∞) := fun ω i => Y i ω
    let W : Ω → (Finset.Ico k K → ℝ≥0∞) := fun ω i => Y i ω
    have hVW : IndepFun V W P := hi.indepFun_finset _ _
      (Finset.disjoint_left.mpr fun i hi hj =>
        (Finset.mem_range.mp hi).not_ge (Finset.mem_Ico.mp hj).1) hY
    let ex : (Finset.range k → ℝ≥0∞) → ℕ → ℝ≥0∞ :=
      fun v i => if h : i ∈ Finset.range k then v ⟨i, h⟩ else 1
    let T : ℕ → (Finset.range k → ℝ≥0∞) → ℝ≥0∞ :=
      fun j v => ∏ i ∈ Finset.range j, ex v i
    have hexm : ∀ i, Measurable fun v => ex v i := by
      intro i
      by_cases h : i ∈ Finset.range k
      · simp only [ex, dif_pos h]; exact measurable_pi_apply _
      · simp only [ex, dif_neg h]; exact measurable_const
    have hTm : ∀ j, Measurable (T j) := fun j => Finset.measurable_prod _ fun i _ => hexm i
    have hTS : ∀ j ≤ k, ∀ ω, T j (V ω) = S j ω := by
      intro j hj ω
      apply Finset.prod_congr rfl
      intro i hi
      have hik := Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hj)
      simp only [ex, dif_pos hik, V]
    let A : Set (Finset.range k → ℝ≥0∞) := {v | a ≤ T k v ∧ ∀ j < k, T j v < a}
    have hAm : MeasurableSet A := by
      have hp : MeasurableSet {v | ∀ j < k, T j v < a} := by
        simp only [setOf_forall]
        exact .iInter fun j => .iInter fun _ => measurableSet_lt (hTm j) measurable_const
      exact (measurableSet_le measurable_const (hTm k)).inter hp
    have hEA : ∀ ω, ω ∈ E k ↔ V ω ∈ A := by
      intro ω
      simp only [E, A, mem_setOf_eq, hTS k le_rfl]
      exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [hTS j hj.le]
    let U : Ω → ℝ≥0∞ := (E k).indicator (S k)
    let R : Ω → ℝ≥0∞ := fun ω => ∏ i ∈ Finset.Ico k K, Y i ω
    have hUV : ∀ ω, U ω = A.indicator (T k) (V ω) := by
      intro ω
      by_cases h : ω ∈ E k
      · simp only [U, indicator_of_mem h, indicator_of_mem ((hEA ω).mp h), hTS k le_rfl]
      · simp only [U, indicator_of_notMem h, indicator_of_notMem (mt (hEA ω).mpr h)]
    have hRW : ∀ ω, R ω = ∏ i : Finset.Ico k K, W ω i := by
      intro ω
      exact (Finset.prod_coe_sort _ _).symm
    let prodW : (Finset.Ico k K → ℝ≥0∞) → ℝ≥0∞ := fun w => ∏ i, w i
    have hprodW : Measurable prodW := Finset.measurable_prod _ fun i _ => measurable_pi_apply i
    have hcomp : IndepFun (fun ω => A.indicator (T k) (V ω))
        (fun ω => ∏ i : Finset.Ico k K, W ω i) P :=
      hVW.comp ((hTm k).indicator hAm) hprodW
    have hUR : IndepFun U R P := hcomp.congr
      (ae_of_all _ fun ω => (hUV ω).symm) (ae_of_all _ fun ω => (hRW ω).symm)
    have hUm : Measurable U := (hSm k).indicator (hEm k)
    have hRm : Measurable R := Finset.measurable_prod _ fun i _ => hY i
    have hR1 : 1 ≤ ∫⁻ ω, R ω ∂P := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ Y hi hY]
      exact Finset.one_le_prod' fun i _ => h1 i
    have hsplit : ∀ ω, S K ω = S k ω * R ω := by
      intro ω
      exact (Finset.prod_range_mul_prod_Ico _ hkK).symm
    calc
      a * P (E k) = ∫⁻ _ in E k, a ∂P := by simp
      _ ≤ ∫⁻ ω in E k, S k ω ∂P := setLIntegral_mono' (hEm k) fun ω hω => hω.1
      _ = ∫⁻ ω, U ω ∂P := (lintegral_indicator (hEm k) _).symm
      _ ≤ (∫⁻ ω, U ω ∂P) * ∫⁻ ω, R ω ∂P := le_mul_of_one_le_right' hR1
      _ = ∫⁻ ω, U ω * R ω ∂P :=
        (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hUm hRm hUR).symm
      _ = ∫⁻ ω in E k, S K ω ∂P := by
        rw [← lintegral_indicator (hEm k)]
        apply lintegral_congr
        intro ω
        by_cases h : ω ∈ E k
        · simp only [U, indicator_of_mem h, hsplit]
        · simp only [U, indicator_of_notMem h, zero_mul]
  calc
    _ ≤ a * P (⋃ k ∈ Finset.range (K + 1), E k) := mul_le_mul' le_rfl (measure_mono hsub)
    _ ≤ a * ∑ k ∈ Finset.range (K + 1), P (E k) :=
      mul_le_mul' le_rfl (measure_biUnion_finset_le _ _)
    _ = ∑ k ∈ Finset.range (K + 1), a * P (E k) := Finset.mul_sum ..
    _ ≤ ∑ k ∈ Finset.range (K + 1), ∫⁻ ω in E k, S K ω ∂P := Finset.sum_le_sum key
    _ = ∫⁻ ω in ⋃ k ∈ Finset.range (K + 1), E k, S K ω ∂P :=
      (lintegral_biUnion_finset hd (fun k _ => hEm k) _).symm
    _ ≤ ∫⁻ ω, S K ω ∂P := setLIntegral_le_lintegral _ _

end CriticalFK.P31
