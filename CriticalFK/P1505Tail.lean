import CriticalFK.P1505Free
import CriticalFK.P1431
import CriticalFK.P1331Retained
import CriticalFK.P1330Tails

/-! Mean over the blocks of the scaled mass of large sweeps, the conditional bound, and
tightness of the block rows. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1505
open I01 P1298 P1431

/-- Scaled mass of the completions whose sweep number i is larger than A. -/
def tailTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (i : Fin c.key.schema.sweeps) (A : ℝ) : ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c,
    if A < wordSize P (n.2.2 i) then nuisanceMass c P a n else 0

def tailConst (c : FiniteChartCode) (C : ℝ) : ℝ :=
  (8 * Real.exp 1) ^ Fintype.card (FreeChunk c) *
    (8 * Real.exp 1) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
    (4 * Real.exp 2) ^ (Fintype.card (FreeSweep c) - 1) * C ^ c.blocks * (4 * Real.exp 2)

theorem tail_mean (c : FiniteChartCode) (hc : c.Separable) (δ' C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ' * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (i₀ : FreeSweep c) (A : ℝ) (hA : 2 ≤ A) :
    ∫⁻ a in longBlocks c δ' P, tailTotal c P a i₀.1 A
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      ENNReal.ofReal (tailConst c C * Real.exp (-A / 2)) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  set η := Real.exp (-A / 2) with hη
  have hη0 : 0 < η := Real.exp_pos _
  let sh (n : NuisanceStage c) : ℝ≥0∞ :=
    if A < wordSize P (n.2.2 i₀.1) then freeMass c P n else 0
  have hsh : ∑' n, sh n ≤ ENNReal.ofReal η * ∑' n, wideMass c P n := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    simp only [sh]
    split_ifs with h
    · exact free_gain c P hP i₀ A hA n h
    · exact zero_le
  have h1 : ∀ n : NuisanceStage c, ∫⁻ a in longBlocks c δ' P,
      (if A < wordSize P (n.2.2 i₀.1) then nuisanceMass c P a n else 0) ∂μ ≤ sh n * κ := by
    intro n
    let S : Set (BlockAtoms c) := {a | n.2.1 ∈ completionFiber c a n.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if A < wordSize P (n.2.2 i₀.1) then
        nuisanceMass c P a n else 0) = S.indicator (fun _ => sh n) a := by
      intro a
      rw [nuisance_free, indicator_apply]
      simp only [sh, S, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ' C P hP h n.1 n.2.1)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ' P, tailTotal c P a i₀.1 A ∂μ ≤
      completionScale c P * ((∑' n, sh n) * κ) := by
    unfold tailTotal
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
  have h4 : ∑' n, sh n ≤ ENNReal.ofReal
      ((8 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        ((8 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          (4 * Real.exp 2 * η * T * (4 * Real.exp 2 * T) ^ (Fintype.card (FreeSweep c) - 1)))) := by
    refine hsh.trans ((mul_le_mul_right (wide_sum c P hP) _).trans ?_)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) ≤
        (8 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) :=
      pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) _
    have e2 : (4 * Real.exp 2 * T) ^ Fintype.card (FreeSweep c) =
        4 * Real.exp 2 * T * (4 * Real.exp 2 * T) ^ (Fintype.card (FreeSweep c) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    have e3 : 4 * Real.exp 1 * (2 * P) = 8 * Real.exp 1 * P := by ring
    rw [e3, ← hTdef, e2]
    calc _ = (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        ((8 * Real.exp 1 * P) ^ (c.firsts - 2 * Fintype.card (FreeSweep c)) *
          (4 * Real.exp 2 * η * T *
            (4 * Real.exp 2 * T) ^ (Fintype.card (FreeSweep c) - 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 (by positivity)
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left h4 _) _).trans ?_)
  rw [h3, completionScale, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal ((powers_cancel P T (Real.sqrt P) (8 * Real.exp 1)
    (4 * Real.exp 2) (4 * Real.exp 2 * η) (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity)
    (by positivity) (by positivity) _ _ _ _ _ hs hD (rank_le c)).trans (le_of_eq ?_))
  rw [tailConst]; ring

/-- Conditional probability of a set of completions with small scaled mass. -/
theorem conditional_le (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (S : NuisanceStage c → Prop) (κ ε : ℝ) (hε : 0 < ε)
    (h1 : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n)
    (h2 : completionScale c P * (∑' n, if S n then nuisanceMass c P a n else 0) ≤
      ENNReal.ofReal (ε * κ)) :
    nuisanceLaw c P a {n | S n} ≤ ENNReal.ofReal ε := by
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP a ha
  have hs0 := completionScale_ne_zero c hP
  have hst : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hsum : S13.atomicLaw (nuisanceMass c P a) {n | S n} =
      ∑' n : NuisanceStage c, if S n then nuisanceMass c P a n else 0 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : S n
    · simp [hn]
    · simp [hn]
  rw [he, Measure.smul_apply, smul_eq_mul, hsum]
  set T := S13.atomicLaw (nuisanceMass c P a) univ
  have hT : T = ∑' n, nuisanceMass c P a n := P309.atomicLaw_univ _
  rw [← hT] at h1
  set s := ∑' n : NuisanceStage c, if S n then nuisanceMass c P a n else 0
  have h3 : completionScale c P * s ≤ completionScale c P * (ENNReal.ofReal ε * T) := by
    calc _ ≤ ENNReal.ofReal (ε * κ) := h2
      _ = ENNReal.ofReal ε * ENNReal.ofReal κ := ENNReal.ofReal_mul hε.le
      _ ≤ ENNReal.ofReal ε * (completionScale c P * T) := mul_le_mul_right h1 _
      _ = _ := by ring
  have h4 : s ≤ ENNReal.ofReal ε * T := (ENNReal.mul_le_mul_iff_right hs0 hst).1 h3
  calc T⁻¹ * s ≤ T⁻¹ * (ENNReal.ofReal ε * T) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ε * (T⁻¹ * T) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel t0 t1, mul_one]

/-- A nuisance event which is conditionally small off a bad set of blocks. -/
theorem reference_le (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (S : NuisanceStage c → Prop) (Q : Set (BlockAtoms c)) (ε : ℝ≥0∞)
    (h : ∀ a ∈ supported c, a ∉ Q → nuisanceLaw c P a {n | S n} ≤ ε) :
    completedReferenceLaw c P {k | S k.2} ≤
      (Measure.pi fun b => referenceBlockLaw c b P) Q + ε := by
  have := fun b => blockLaw_probability c b P
  have hprob := fun a => P562.nuisanceLaw_probability c P a
  have hker := S13.kernelOrZero_markov (nuisanceLaw c P) (measurable_of_countable _) hprob
  have hS : MeasurableSet {k : RawChartKey c | S k.2} := (Set.to_countable _).measurableSet
  have hQ : MeasurableSet Q := (Set.to_countable _).measurableSet
  rw [completedReferenceLaw, Measure.compProd_apply hS]
  have hbd : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P),
      S13.kernelOrZero (nuisanceLaw c P) a (Prod.mk a ⁻¹' {k : RawChartKey c | S k.2}) ≤
        Q.indicator 1 a + ε := by
    have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
      blocks_supported c hc P hP
    filter_upwards [hsup] with a ha
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    by_cases hq : a ∈ Q
    · rw [indicator_of_mem hq]
      have := hprob a
      exact prob_le_one.trans le_self_add
    · exact (h a ha hq).trans le_add_self
  refine (lintegral_mono_ae hbd).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hQ, lintegral_const,
    measure_univ, mul_one]

/-- One row number of one block, along the extraction. -/
theorem row_tail (hB : I01.BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L)
    (c : FiniteChartCode) (b : Fin c.blocks) (i : Fin (c.dim b)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ j in atTop, (Measure.pi fun b => referenceBlockLaw c b (p.scale j))
      {a | R < |rowsOf c (p.scale j) a b i|} ≤ ε := by
  have hf : Continuous fun e : BlockParameter × BlockPayload => e.1.1 i.val := by fun_prop
  have ht := (P1331.blockPair_tight hB p F L hex c b).map hf
  rw [← range_comp] at ht
  obtain ⟨R, hR⟩ := P1330.scalarTails_of_tight_map
    (fun j => referencePairLaw c b (p.scale j) (F j c b)) (fun _ e => e.1.1 i.val)
    (fun _ => hf.measurable) ht ε hε
  refine ⟨R, ?_⟩
  filter_upwards [hR] with j hj
  have := fun b => blockLaw_probability c b (p.scale j)
  have := P562.blockSeedsLaw_probability
  let S : Set (BlockAtom c b) := {z | R < |(z.1.2 i : ℝ) / p.scale j|}
  have h1 := (measurePreserving_eval (fun b => referenceBlockLaw c b (p.scale j)) b).measure_preimage
    (s := S) (Set.to_countable _).measurableSet.nullMeasurableSet
  refine (le_of_eq h1).trans (le_trans (le_of_eq ?_) hj)
  rw [referencePairLaw, Measure.map_apply (hB.1 c b _ _ (hex.2.1.1 j c b))
    (measurableSet_lt measurable_const hf.measurable.abs), augmentedReferenceLaw]
  have h2 : (fun z : BlockAtom c b × BlockSeeds => (blockParameter z.1 (p.scale j),
      blockPayload z.1 z.2 (p.scale j) (F j c b))) ⁻¹' {e | R < |e.1.1 i.val|} = S ×ˢ univ := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, parameter_row, mem_prod, mem_univ, and_true, S]
  rw [h2, Measure.prod_prod, measure_univ, mul_one]

/-- All row numbers of all blocks. -/
theorem rows_tail (hB : I01.BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L)
    (c : FiniteChartCode) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ j in atTop, (Measure.pi fun b => referenceBlockLaw c b (p.scale j))
      {a | ¬ ∀ b i, |rowsOf c (p.scale j) a b i| ≤ B} ≤ ε := by
  let I := Σ b : Fin c.blocks, Fin (c.dim b)
  obtain ⟨ε', hε', hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' I
  choose R hR using fun s : I => row_tail hB p F L hex c s.1 s.2 (ε' s) (by exact_mod_cast hε' s)
  refine ⟨∑ s, |R s|, ?_⟩
  filter_upwards [eventually_all.2 hR] with j hj
  refine (measure_mono (t := ⋃ s : I, {a | R s < |rowsOf c (p.scale j) a s.1 s.2|}) ?_).trans
    ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hj).trans hsum.le))
  intro a ha
  simp only [mem_ofPred_eq, not_forall, not_le] at ha
  obtain ⟨b, i, h⟩ := ha
  refine mem_iUnion.2 ⟨⟨b, i⟩, lt_of_le_of_lt ?_ h⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun s : I => |R s|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨b, i⟩ : I)))

end CriticalFK.P1505
