import CriticalFK.P966Rows
import CriticalFK.P966ActualMain
import CriticalFK.P551Plan
import CriticalFK.P1402Bias

/-! P966: the base coordinates of a block are tight under the reference law, and the final statement `Gap5_of`. -/
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P966
open I01 S08

variable {c : FiniteChartCode} {b : Fin c.blocks}

/-- What is wanted of the first stage of a block. -/
structure Tame (Ks : Fin (compiledLayout c b).sweeps.length → Set S12.SidePath)
    (Kr : Fin (compiledLayout c b).chunks.length → Set S12.SidePath) (M P : ℝ)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length) : Prop where
  sweep : ∀ i, Good (Ks i) M P (List.ofFn (a.1.2 i))
  run : ∀ i, runPath P (a.2.2 i) ∈ Kr i ∧ (a.2.1 i : ℝ) ≤ M * P ∧ ((a.2.2 i).sum : ℝ) ≤ M * P

theorem Good.mono {K : Set S12.SidePath} {M M' P : ℝ} (hP : 1 < P) (hM : M ≤ M') {l : List DecoStep} (h : Good K M P l) :
    Good K M' P l := by
  have h1 : M * P ≤ M' * P := mul_le_mul_of_nonneg_right hM (by linarith)
  exact ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right hM (P163.clock_pos hP).le), h.2.2.1.trans h1, h.2.2.2.1.trans h1,
    fun z hz => (h.2.2.2.2 z hz).trans h1⟩

theorem Tame.fit {Ks Kr} {M P : ℝ} {a} (h : Tame (c := c) (b := b) Ks Kr M P a) : Fit M P a :=
  ⟨fun i => by rw [raw_endpoint]; exact ⟨(h.sweep i).2.2.1, (h.sweep i).2.2.2.1⟩, fun i => (h.run i).2⟩

theorem first_tame (c : FiniteChartCode) (b : Fin c.blocks) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Ks Kr, (∀ i, IsCompact (Ks i)) ∧ (∀ i, IsCompact (Kr i)) ∧ ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      stageLaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length (P j)
        {a | Tame (c := c) (b := b) Ks Kr M (P j) a}ᶜ ≤ ε := by
  set s := (compiledLayout c b).sweeps.length
  set t := (compiledLayout c b).chunks.length
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' (Fin s ⊕ Fin t)
  have hδ' : ∀ i, (0 : ℝ≥0∞) < δ i := fun i => by exact_mod_cast hδ i
  choose Ks hKs Ms hMs h1 using fun i : Fin s => stage_sweeps hP (s := s) (t := t) i (hδ' (.inl i))
  choose Kr hKr Mr hMr h2 using fun i : Fin t => stage_runs hP (s := s) (t := t) i (hδ' (.inr i))
  set M := 1 + ∑ i, Ms i + ∑ i, Mr i
  have hsM : ∀ i, Ms i ≤ M := fun i => by
    have e1 := Finset.single_le_sum (f := Ms) (fun k _ => (hMs k).le) (Finset.mem_univ i)
    have e2 : 0 ≤ ∑ i, Mr i := Finset.sum_nonneg fun k _ => (hMr k).le
    simp only [M]; linarith
  have hrM : ∀ i, Mr i ≤ M := fun i => by
    have e1 := Finset.single_le_sum (f := Mr) (fun k _ => (hMr k).le) (Finset.mem_univ i)
    have e2 : 0 ≤ ∑ i, Ms i := Finset.sum_nonneg fun k _ => (hMs k).le
    simp only [M]; linarith
  have hM : 0 < M := by
    have e1 : 0 ≤ ∑ i, Mr i := Finset.sum_nonneg fun k _ => (hMr k).le
    have e2 : 0 ≤ ∑ i, Ms i := Finset.sum_nonneg fun k _ => (hMs k).le
    simp only [M]; linarith
  refine ⟨Ks, Kr, hKs, hKr, M, hM, ?_⟩
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2, hP.eventually_gt_atTop 1] with j g1 g2 hj
  let B : Fin s ⊕ Fin t → Set (ReferenceRaw s t) := fun i => match i with
    | .inl i => {a | ¬ Good (Ks i) (Ms i) (P j) (List.ofFn (a.1.2 i))}
    | .inr i => {a | ¬(runPath (P j) (a.2.2 i) ∈ Kr i ∧ (a.2.1 i : ℝ) ≤ Mr i * P j ∧ ((a.2.2 i).sum : ℝ) ≤ Mr i * P j)}
  have hB : ∀ i, stageLaw s t (P j) (B i) ≤ δ i := by
    rintro (i | i)
    · exact g1 i
    · exact g2 i
  refine (measure_mono (t := ⋃ i, B i) fun a ha => ?_).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hB).trans hs.le))
  by_contra hn
  rw [mem_iUnion, not_exists] at hn
  refine ha ⟨fun i => (not_not.1 (hn (.inl i))).mono hj (hsM i), fun i => ?_⟩
  obtain ⟨k1, k2, k3⟩ := not_not.1 (hn (.inr i))
  have := mul_le_mul_of_nonneg_right (hrM i) (by linarith : 0 ≤ P j)
  exact ⟨k1, k2.trans this, k3.trans this⟩

/-! ### The size-biased first runs -/

/-- The bias of one chunk has a second moment. -/
theorem run_square : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (h : Prop) (n : ℕ), n ≠ 0 →
    ∑' r : List ℕ, S13.chunkMass n r * P1402.runFactor h r ^ 2 ≤ C := by
  set S : ℝ≥0∞ := ∑' a : ℕ, S13.geometricRunMass a * (((a : ℝ≥0∞) + 1) / 2) ^ 2
  have hS : S ≠ ∞ := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2) (by norm_num)
    have h0 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h : Summable fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (((a : ℝ) + 1) / 2) ^ 2 := by
      refine (((h2.add (h1.mul_left 2)).add h0).mul_left (1 / 8)).congr fun a => ?_
      rw [pow_succ]; ring
    have e : S = ∑' a : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (a + 1) * (((a : ℝ) + 1) / 2) ^ 2) := tsum_congr fun a => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast]
      simp [S03.geometricMass]
    rw [e]; exact h.tsum_ofReal_ne_top
  refine ⟨S + 1, by simp [hS], fun h n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  unfold P1402.runFactor
  by_cases hh : h
  · simp only [hh, ite_true]
    have := P1402.head_sum (fun a => (((a : ℝ≥0∞) + 1) / 2) ^ 2) (fun _ => 1) m 0
    simp only [mul_one, P309.D7_14_raw_of.1] at this
    exact this.le.trans le_self_add
  · simp only [hh, ite_false, one_pow, mul_one, P309.D7_14_raw_of.1]; exact le_add_self

/-- The law of the first stage with the size-biased first runs. -/
def biasLaw {k : ℕ} (l : ReferenceLayout k) (P : ℝ) : Measure (ReferenceRaw l.sweeps.length l.chunks.length) :=
  S13.normalizeOr (referenceCemetery l.sweeps.length l.chunks.length) (S13.atomicLaw (P1402.blockMass l P))

theorem bias_le {k : ℕ} (l : ReferenceLayout k) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ P : ℝ, 1 < P → ∀ K : ℕ, K ≠ 0 →
    ∀ E, biasLaw l P E ≤ K * stageLaw l.sweeps.length l.chunks.length P E + (K : ℝ≥0∞)⁻¹ * C := by
  obtain ⟨C, hC, h2⟩ := run_square
  refine ⟨C ^ l.chunks.length, ENNReal.pow_ne_top hC, fun P hP K hK E => ?_⟩
  set w : ReferenceRaw l.sweeps.length l.chunks.length → ℝ≥0∞ := S13.rawReferenceMass stepDecorationMass P
  have hsq : ∑' a, w a * headBias l a ^ 2 ≤ C ^ l.chunks.length * ∑' a, w a := by
    have h := P1402.raw_mono P (s := l.sweeps.length) (t := l.chunks.length)
      (fun j _ r => P1402.runFactor (l.chunks[j] ∈ l.heads) r ^ 2) (fun _ _ _ => C)
      (fun j n hn => (h2 _ n hn).trans
        (show C ≤ ∑' r : List ℕ, S13.chunkMass n r * C by rw [ENNReal.tsum_mul_right, P309.D7_14_raw_of.1, one_mul])) fun _ _ => 1
    simp only [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow] at h
    rw [ENNReal.tsum_mul_right, mul_comm] at h
    simpa only [P1402.headBias_eq] using h
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  have hpt : ∀ a, headBias l a ≤ K + (K : ℝ≥0∞)⁻¹ * headBias l a ^ 2 := fun a => by
    rcases le_total (headBias l a) K with h | h
    · exact h.trans le_self_add
    · refine le_trans ?_ le_add_self
      calc headBias l a = (K : ℝ≥0∞)⁻¹ * (K * headBias l a) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 (ENNReal.natCast_ne_top K), one_mul]
        _ ≤ _ := by rw [sq]; gcongr
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  set Z := ∑' a, w a with hZ
  have hZ' : Z = _ := stage_total P
  have h0 : Z ≠ 0 := by
    rw [hZ']; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => total_pos hT) (Finset.prod_ne_zero_iff.2 fun _ _ => total_pos hP0)
  have h1 : Z ≠ ⊤ := by
    rw [hZ']; exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => total_top hT) (ENNReal.prod_ne_top fun _ _ => total_top hP0)
  have hu : S13.atomicLaw w univ = Z := P309.atomicLaw_univ _
  have hu' : S13.atomicLaw (P1402.blockMass l P) univ = Z := (P1402.block_total l P).trans hu
  have e1 : biasLaw l P E = Z⁻¹ * ∑' a, E.indicator (P1402.blockMass l P) a := by
    rw [biasLaw, S13.normalizeOr, hu', ite_eq_right (not_or.2 ⟨h0, h1⟩), Measure.smul_apply, atomic_apply, smul_eq_mul]
  have e2 : stageLaw l.sweeps.length l.chunks.length P E = Z⁻¹ * ∑' a, E.indicator w a := by
    rw [stageLaw, S13.normalizeOr, hu, ite_eq_right (not_or.2 ⟨h0, h1⟩), Measure.smul_apply, atomic_apply, smul_eq_mul]
  have h3 : ∑' a, E.indicator (P1402.blockMass l P) a ≤
      K * ∑' a, E.indicator w a + (K : ℝ≥0∞)⁻¹ * (C ^ l.chunks.length * Z) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right hsq _))
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases h : a ∈ E
    · rw [indicator_of_mem h, indicator_of_mem h]
      calc _ ≤ w a * (K + (K : ℝ≥0∞)⁻¹ * headBias l a ^ 2) := mul_le_mul_right (hpt a) _
        _ = _ := by ring
    · rw [indicator_of_notMem h]; exact zero_le
  rw [e1, e2]
  calc _ ≤ Z⁻¹ * (K * ∑' a, E.indicator w a + (K : ℝ≥0∞)⁻¹ * (C ^ l.chunks.length * Z)) := mul_le_mul_right h3 _
    _ = K * (Z⁻¹ * ∑' a, E.indicator w a) + (K : ℝ≥0∞)⁻¹ * C ^ l.chunks.length * (Z⁻¹ * Z) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 h1, mul_one]

/-- Rare events of the plain first stage are rare for the biased one, uniformly in the scale. -/
theorem bias_small {k : ℕ} (l : ReferenceLayout k) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ P : ℝ, 1 < P →
    ∀ E, stageLaw l.sweeps.length l.chunks.length P E ≤ δ → biasLaw l P E ≤ ε := by
  obtain ⟨C, hC, h⟩ := bias_le l
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have ht : Tendsto (fun K : ℕ => (K : ℝ≥0∞)⁻¹ * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (.inr hC)
  obtain ⟨K, hK, hK0⟩ := ((ht.eventually_le_const hε2).and (eventually_ne_atTop 0)).exists
  refine ⟨ε / 2 / K, ENNReal.div_pos hε2.ne' (ENNReal.natCast_ne_top K), fun P hP E hE => ?_⟩
  exact (h P hP K hK0 E).trans ((add_le_add ((mul_le_mul_right hE _).trans ENNReal.mul_div_le) hK).trans_eq (ENNReal.add_halves ε))

theorem first_law (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) :
    S13.firstLaw (chartReferenceRecipe c b) P = biasLaw (compiledLayout c b) P := rfl

theorem completion_law (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (a) :
    S13.completionLaw (chartReferenceRecipe c b) P a =
      S13.fiberLaw (localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a) P 1 0 := rfl

theorem terminal_mass (c : FiniteChartCode) (b : Fin c.blocks) : (chartReferenceRecipe c b).terminalMass = fun o ds =>
    ∏ j, S13.terminalAtomMass (terminalDegree (compiledProgram c).compile b o (compiledLayout c b).terminals[j]) (ds j) := rfl

/-- `first_tame` for the first stage of the reference recipe. -/
theorem first_biased (c : FiniteChartCode) (b : Fin c.blocks) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Ks Kr, (∀ i, IsCompact (Ks i)) ∧ (∀ i, IsCompact (Kr i)) ∧ ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      S13.firstLaw (chartReferenceRecipe c b) (P j) {a | Tame (c := c) (b := b) Ks Kr M (P j) a}ᶜ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := bias_small (compiledLayout c b) hε
  obtain ⟨Ks, Kr, hKs, hKr, M, hM, h1⟩ := first_tame c b hP hδ
  refine ⟨Ks, Kr, hKs, hKr, M, hM, ?_⟩
  filter_upwards [h1, hP.eventually_gt_atTop 1] with j g1 hj
  rw [first_law]
  exact h (P j) hj _ g1

/-- With probability close to one the whole atom is of the order of the scale. -/
theorem atom_tame (c : FiniteChartCode) (b : Fin c.blocks) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Ks Kr, (∀ i, IsCompact (Ks i)) ∧ (∀ i, IsCompact (Kr i)) ∧ ∃ M : ℝ, 0 < M ∧ ∀ᶠ j in atTop,
      augmentedReferenceLaw c b (P j) {z | ¬ (Tame Ks Kr M (P j) z.1.1.1 ∧ (∀ i, |(z.1.1.2 i : ℝ)| ≤ M * P j) ∧
        ∀ i, ((z.1.2 i).1 : ℝ) ≤ M * P j)} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨Ks, Kr, hKs, hKr, M, hM, h1⟩ := first_biased c b hP hε2
  obtain ⟨R, hR, h2⟩ := rows_given (compiledProgram c).compile b (compiledLayout c b) hM hε2
  refine ⟨Ks, Kr, hKs, hKr, max M R, hM.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [h1, hP.eventually_gt_atTop 1] with j g1 hj
  have hP0 : 0 < P j := by linarith
  have hMm : M * P j ≤ max M R * P j := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le
  have hRm : R * P j ≤ max M R * P j := mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le
  set B : Set (BlockAtom c b) := {z | ¬ (Tame Ks Kr (max M R) (P j) z.1.1 ∧ (∀ i, |(z.1.2 i : ℝ)| ≤ max M R * P j) ∧
        ∀ i, ((z.2 i).1 : ℝ) ≤ max M R * P j)}
  have hprob := P551.blockSeeds_probability
  have e : {z : BlockAtom c b × BlockSeeds | ¬ (Tame Ks Kr (max M R) (P j) z.1.1.1 ∧ (∀ i, |(z.1.1.2 i : ℝ)| ≤ max M R * P j) ∧
        ∀ i, ((z.1.2 i).1 : ℝ) ≤ max M R * P j)} = B ×ˢ univ := by ext z; simp [B]
  unfold augmentedReferenceLaw
  rw [e, Measure.prod_prod, measure_univ, mul_one]
  refine (three_stage (chartReferenceRecipe c b) (P j) B {a | Tame Ks Kr M (P j) a}
    (fun _ => {o | ∃ i, R * P j < |(o i : ℝ)|}ᶜ) g1 (fun a ha => ?_) fun a ha o ho => ?_).trans_eq (ENNReal.add_halves ε)
  · rw [compl_compl, completion_law]
    exact h2 (P j) hj.le a (Tame.fit ha)
  · have hrow : ∀ i, |(o i : ℝ)| ≤ R * P j := fun i => not_lt.1 fun h => ho ⟨i, h⟩
    have hnull := fun i => terminal_null (fun o i => terminalDegree (compiledProgram c).compile b o (compiledLayout c b).terminals[i])
      (chartReferenceRecipe c b) (terminal_mass c b) rfl o i
    refine measure_mono_null (fun d hd => ?_) (measure_iUnion_null hnull)
    by_contra hn
    rw [mem_iUnion, not_exists] at hn
    refine hd ⟨⟨fun i => (ha.sweep i).mono hj (le_max_left _ _), fun i =>
      ⟨(ha.run i).1, (ha.run i).2.1.trans hMm, (ha.run i).2.2.trans hMm⟩⟩, fun i => (hrow i).trans hRm, fun i => ?_⟩
    rcases not_not.1 (hn i) with h | h
    · change ((d i).1 : ℝ) ≤ _
      rw [h]; push_cast; positivity
    · obtain ⟨k, hk⟩ := degree_row _ _ _ h
      change ((d i).1 : ℝ) ≤ _
      have h5 : (((d i).1 : ℕ) : ℝ) = (o k : ℝ) := by rw [hk]; simp
      rw [h5]
      exact (le_abs_self _).trans ((hrow k).trans hRm)

section OTs
variable {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
include hP

theorem ref_real {h : ℕ → BlockAtom c b → ℝ}
    (H : ∀ Ks Kr, ∀ M : ℝ, 0 < M → ∃ R : ℝ, ∀ᶠ j in atTop, ∀ a : BlockAtom c b, Tame Ks Kr M (P j) a.1.1 →
      (∀ i, |(a.1.2 i : ℝ)| ≤ M * P j) → (∀ i, ((a.2 i).1 : ℝ) ≤ M * P j) → |h j a| ≤ R) :
    OT (fun j => augmentedReferenceLaw c b (P j)) fun j z => h j z.1 := by
  have := fun j => P551.augmentedReference_probability c b (P j)
  refine OT.real (fun j => ((measurable_of_countable (h j)).comp measurable_fst).aemeasurable) fun ε hε => ?_
  obtain ⟨Ks, Kr, -, -, M, hM, h1⟩ := atom_tame c b hP hε
  obtain ⟨R, hR⟩ := H Ks Kr M hM
  refine ⟨R, ?_⟩
  filter_upwards [h1, hR] with j g1 g2
  refine (measure_mono fun z hz hz' => ?_).trans g1
  exact absurd (g2 z.1 hz'.1 hz'.2.1 hz'.2.2) (not_le.2 hz)

theorem ref_path {h : ℕ → BlockAtom c b → S12.SidePath}
    (H : ∀ Ks Kr, (∀ i, IsCompact (Ks i)) → (∀ i, IsCompact (Kr i)) → ∃ K : Set S12.SidePath, IsCompact K ∧
      ∀ M j, ∀ a : BlockAtom c b, Tame Ks Kr M (P j) a.1.1 → h j a ∈ K) :
    OT (fun j => augmentedReferenceLaw c b (P j)) fun j z => h j z.1 := by
  have := fun j => P551.augmentedReference_probability c b (P j)
  have : TopologicalSpace.MetrizableSpace S12.SidePath := P574.path_metrizable
  have : StandardBorelSpace S12.SidePath := P574.path_standard
  refine OT.near (fun j => ((measurable_of_countable (h j)).comp measurable_fst).aemeasurable) fun ε hε => ?_
  obtain ⟨Ks, Kr, k1, k2, M, hM, h1⟩ := atom_tame c b hP hε
  obtain ⟨K, hK, h2⟩ := H Ks Kr k1 k2
  refine ⟨K, hK, fun U _ hU => h1.mono fun j g1 => (measure_mono fun z hz hz' => ?_).trans g1⟩
  exact hz (hU (h2 M j z.1 hz'.1))

/-- The greatest detached perimeter of a sweep. -/
def topChild (a : BlockAtom c b) (i : Fin (compiledLayout c b).sweeps.length) : ℕ :=
  Finset.univ.sup fun k => (a.1.1.1.2 i k).2.2.1

theorem reference_ot : BlockOT (c := c) (b := b) (fun j => augmentedReferenceLaw c b (P j)) (fun _ z => z.1) P where
  rows i := ref_real hP (h := fun j a => (a.1.2 i : ℝ) / P j) fun Ks Kr M hM => ⟨M, by
    filter_upwards [hP.eventually_gt_atTop 0] with j hj a _ h _
    rw [abs_div, abs_of_pos hj, div_le_iff₀ hj]; exact h i⟩
  time i := ref_real hP (h := fun j a => (a.1.1.1.1 i : ℝ) / F05.peelingTime (P j)) fun Ks Kr M hM => ⟨M, by
    filter_upwards [hP.eventually_gt_atTop 1] with j hj a h _ _
    have hT := P163.clock_pos hj
    have h1 := (h.sweep i).2.1
    rw [List.length_ofFn] at h1
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hT]; exact h1⟩
  outer i := ref_real hP (h := fun j a => (a.1.1.2.1 i : ℝ) / P j) fun Ks Kr M hM => ⟨M, by
    filter_upwards [hP.eventually_gt_atTop 0] with j hj a h _ _
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hj]; exact (h.run i).2.1⟩
  sweep s := by
    simp only [blockSweepPath_eq]
    by_cases hs : s < (compiledLayout c b).sweeps.length
    · simp only [hs, dite_true]
      refine ref_path hP (h := fun j a => stepWordPath (P j) (List.ofFn fun k => (a.1.1.1.2 ⟨s, hs⟩ k).1))
        fun Ks Kr h1 _ => ⟨Ks ⟨s, hs⟩, h1 _, fun M j a h => ?_⟩
      have := (h.sweep ⟨s, hs⟩).1
      rw [List.map_ofFn] at this
      exact this
    · simp only [hs, dite_false, stepWordPath_nil]
      exact .const _
  run s := by
    simp only [blockRunPath_eq]
    by_cases hs : s < (compiledLayout c b).chunks.length
    · simp only [hs, dite_true]
      exact ref_path hP (h := fun j a => runPath (P j) (a.1.1.2.2 ⟨s, hs⟩))
        fun Ks Kr _ h1 => ⟨Kr ⟨s, hs⟩, h1 _, fun M j a h => (h.run ⟨s, hs⟩).1⟩
    · simp only [hs, dite_false, runPath_nil]
      exact .const _
  child i ε hε := by
    have h := ref_real (c := c) (b := b) hP (h := fun j a => (topChild a i : ℝ) / P j) fun Ks Kr M hM => ⟨M, by
      filter_upwards [hP.eventually_gt_atTop 0] with j hj a h _ _
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hj]
      have h5 : topChild a i ≤ ⌊M * P j⌋₊ := Finset.sup_le fun n _ => Nat.le_floor
        ((h.sweep i).2.2.2.2 _ ((List.mem_ofFn' _ _).2 ⟨n, rfl⟩))
      exact (Nat.cast_le.2 h5).trans (Nat.floor_le (by positivity))⟩
    obtain ⟨C, hC⟩ := h.tail hε
    refine ⟨C, fun j => (measure_mono fun z hz => ?_).trans (hC j)⟩
    obtain ⟨k, hk⟩ := hz
    refine lt_of_lt_of_le hk ?_
    change |(((z.1.1.1.1.2 i k).2.2.1 : ℕ) : ℝ) / P j| ≤ |(topChild z.1 i : ℝ) / P j|
    rw [abs_div, abs_div, Nat.abs_cast, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2
      (Finset.le_sup (f := fun k => (z.1.1.1.1.2 i k).2.2.1) (Finset.mem_univ k))) (abs_nonneg _)
  terminal i := ref_real hP (h := fun j a => ((a.2 i).1 : ℝ) / P j) fun Ks Kr M hM => ⟨M, by
    filter_upwards [hP.eventually_gt_atTop 0] with j hj a _ _ h
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hj]; exact h i⟩

end OTs

theorem referenceBaseTight : P551.ReferenceBaseTight :=
  referenceTight_of fun _ _ hP _ _ => reference_ot hP

/-- The base coordinates of the blocks are tight under the reference laws and under the actual laws. -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P551.Gap5 :=
  ⟨referenceBaseTight, actualBaseTight h1 h3⟩

end CriticalFK.P966
