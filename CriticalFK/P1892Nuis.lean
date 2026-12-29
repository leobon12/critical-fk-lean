import CriticalFK.P1892Free
import CriticalFK.P1757

/-! P1892: under the completed reference law, the lengths of the nuisance sweeps lie in a narrow set (one which
leaves few values of one length, given the blocks and the other lengths) with small probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1892
open I01 P1298 P1431 P1406

variable (c : FiniteChartCode)

/-- Scaled mass of the completions with lengths in E. -/
def winTotal (P : ℝ) (a : BlockAtoms c) (E : Lens c → Prop) : ℝ≥0∞ :=
  completionScale c P * ∑' n : NuisanceStage c, if E (lens c n.2.2) then nuisanceMass c P a n else 0

theorem win_le (P : ℝ) (hP : 1 < P) (a : BlockAtoms c) (i₀ : FreeSweep c) {B N : ℝ≥0∞}
    {E : Lens c → Prop} (hE : Narrow c i₀ B N E) :
    ∑' n : NuisanceStage c, (if E (lens c n.2.2) then nuisanceMass c P a n else 0) ≤
      ∑' u : F07.IntVec c.key.schema.chunks × F07.IntVec c.firsts,
        if u.2 ∈ completionFiber c a u.1 then
          chunkPart P u.1 * ((∏ k, gw P (u.2 k)) * (B * N * rest P i₀ u.2)) else 0 := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun e => ?_
  rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun Y => ?_
  have h : ∀ w : Words c, (if E (lens c w) then nuisanceMass c P a (e, Y, w) else 0) =
      if Y ∈ completionFiber c a e then chunkPart P e * ((∏ k, gw P (Y k)) *
        (if E (lens c w) then ∏ i, P1297.sweepWordMass c P Y i (w i) else 0)) else 0 := by
    intro w
    rw [nuisance_free, freeMass_eq c (by linarith)]
    by_cases h1 : E (lens c w) <;> by_cases h2 : Y ∈ completionFiber c a e <;>
      simp only [h1, h2, ite_true, ite_false, mul_zero, chunkPart]
  refine (le_of_eq (tsum_congr h)).trans ?_
  by_cases h2 : Y ∈ completionFiber c a e
  · simp only [h2, ite_true, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (mul_le_mul_right (words_window P i₀ hE Y) _) _
  · simp only [h2, ite_false, tsum_zero, le_refl]

/-- Mean of the scaled mass over blocks whose retained durations are long. -/
theorem win_mean (hc : c.Separable) (δ' C P : ℝ) (hC : 0 ≤ C) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ' * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (i₀ : FreeSweep c) (B N : ℝ≥0∞) (E : BlockAtoms c → Lens c → Prop) (η : ℝ) (hη : 0 < η)
    (hE : ∀ a, Narrow c i₀ B N (E a))
    (hK : B * N * ENNReal.ofReal (4 * Real.exp 1 * P) ^ 2 ≤ ENNReal.ofReal (η * F05.peelingTime P)) :
    ∫⁻ a in longBlocks c δ' P, winTotal c P a (E a)
        ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤ ENNReal.ofReal (meanConst c C * η) := by
  have := fun b => blockLaw_probability c b P
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  set T := F05.peelingTime P with hTdef
  have hT : 0 < T := peelingTime_pos hP
  have hP0 : 0 < P := by linarith
  have hS : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  set κ : ℝ≥0∞ := ∏ b, ENNReal.ofReal
    (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) with hκ
  let sh (u : F07.IntVec c.key.schema.chunks × F07.IntVec c.firsts) : ℝ≥0∞ :=
    chunkPart P u.1 * ((∏ k, gw P (u.2 k)) * (B * N * rest P i₀ u.2))
  have h1 : ∀ u, ∫⁻ a in longBlocks c δ' P,
      (if u.2 ∈ completionFiber c a u.1 then sh u else 0) ∂μ ≤ sh u * κ := by
    intro u
    let S : Set (BlockAtoms c) := {a | u.2 ∈ completionFiber c a u.1}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    have e : ∀ a : BlockAtoms c, (if u.2 ∈ completionFiber c a u.1 then sh u else 0) =
        S.indicator (fun _ => sh u) a := fun a => by
      rw [indicator_apply]; rfl
    rw [lintegral_congr e, lintegral_indicator_const hS, Measure.restrict_apply hS]
    refine mul_le_mul_right (le_trans (measure_mono ?_) (fibre_mass c hc δ' C P hP h u.1 u.2)) _
    exact fun a ha => ⟨ha.2, ha.1⟩
  have h2 : ∫⁻ a in longBlocks c δ' P, winTotal c P a (E a) ∂μ ≤
      completionScale c P * ((∑' u, sh u) * κ) := by
    unfold winTotal
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    refine mul_le_mul_right ((lintegral_mono fun a => win_le c P hP a i₀ (hE a)).trans ?_) _
    rw [lintegral_tsum fun n => (measurable_of_countable _).aemeasurable, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum h1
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
  refine h2.trans ((mul_le_mul_right (mul_le_mul_left (rest_sum P hP i₀ (B * N) η hK) _) _).trans ?_)
  rw [h3, completionScale, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (powers_cancel P T (Real.sqrt P) (4 * Real.exp 1)
    (2 * Real.exp 2) η (C ^ c.blocks) hP.le hT hS (by positivity) (by positivity) hη.le
    (by positivity) _ _ _ _ _ hs hD (rank_le c))

/-- Narrow sets carry little scaled mass, for most blocks. -/
theorem win_small (hc : c.Separable) (i₀ : FreeSweep c) (ε : ℝ) (hε : 0 < ε) :
    ∃ η P₀ : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P → ∀ (B N : ℝ≥0∞) (E : BlockAtoms c → Lens c → Prop),
      (∀ a, Narrow c i₀ B N (E a)) →
      B * N * ENNReal.ofReal (4 * Real.exp 1 * P) ^ 2 ≤ ENNReal.ofReal (η * F05.peelingTime P) →
      (Measure.pi fun b => referenceBlockLaw c b P)
        {a | ENNReal.ofReal ε ≤ winTotal c P a (E a)} ≤ ENNReal.ofReal ε := by
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  set A₀ := sweepTotal c * (2 * Real.exp 1)
  have hA₀ : 0 ≤ A₀ := by positivity
  let δ' := ε / (2 * (A₀ + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨C, P₀, hd⟩ := P1509.rowDensity c hc δ' hδ'
  set A := meanConst c |C|
  have hA : 0 ≤ A := by simp only [A, meanConst]; positivity
  let δ := ε ^ 2 / (2 * (A + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, P₀, hδ, fun P hP₀ hP B N E hE hK => ?_⟩
  have := fun b => blockLaw_probability c b P
  have hmean := win_mean c hc δ' |C| P (abs_nonneg C) hP (fun b o n d =>
    (hd P hP₀ hP b o n d).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)) i₀ B N E δ hδ hE hK
  set μ := Measure.pi fun b => referenceBlockLaw c b P
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal ε ≤ winTotal c P a (E a)}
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

/-- Conditional probability of the lengths in E where the scaled masses are good. -/
theorem win_conditional (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (E : Lens c → Prop) (κ ε : ℝ) (hε : 0 < ε)
    (h1 : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n)
    (h2 : winTotal c P a E ≤ ENNReal.ofReal (ε * κ)) :
    nuisanceLaw c P a {n | E (lens c n.2.2)} ≤ ENNReal.ofReal ε := by
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP a ha
  have hs0 := completionScale_ne_zero c hP
  have hst : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hsum : S13.atomicLaw (nuisanceMass c P a) {n | E (lens c n.2.2)} =
      ∑' n : NuisanceStage c, if E (lens c n.2.2) then nuisanceMass c P a n else 0 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases hn : E (lens c n.2.2)
    · simp [hn]
    · simp [hn]
  rw [he, Measure.smul_apply, smul_eq_mul, hsum]
  set T := S13.atomicLaw (nuisanceMass c P a) univ
  have hT : T = ∑' n, nuisanceMass c P a n := P309.atomicLaw_univ _
  rw [← hT] at h1
  set s := ∑' n : NuisanceStage c, if E (lens c n.2.2) then nuisanceMass c P a n else 0
  have h3 : completionScale c P * s ≤ completionScale c P * (ENNReal.ofReal ε * T) := by
    calc _ ≤ ENNReal.ofReal (ε * κ) := h2
      _ = ENNReal.ofReal ε * ENNReal.ofReal κ := ENNReal.ofReal_mul hε.le
      _ ≤ ENNReal.ofReal ε * (completionScale c P * T) := mul_le_mul_right h1 _
      _ = _ := by ring
  have h4 : s ≤ ENNReal.ofReal ε * T := (ENNReal.mul_le_mul_iff_right hs0 hst).1 h3
  calc T⁻¹ * s ≤ T⁻¹ * (ENNReal.ofReal ε * T) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ε * (T⁻¹ * T) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel t0 t1, mul_one]

theorem win_reference (hc : c.Separable) (P : ℝ) (hP : 1 < P) (E : BlockAtoms c → Lens c → Prop)
    (κ ε : ℝ) (hε : 0 < ε) (Q : Set (BlockAtoms c))
    (hlow : ∀ a ∈ supported c, a ∉ Q → ENNReal.ofReal κ ≤
      completionScale c P * ∑' n, nuisanceMass c P a n) :
    completedReferenceLaw c P {k | E k.1 (lens c k.2.2.2)} ≤
      (Measure.pi fun b => referenceBlockLaw c b P) Q +
        (Measure.pi fun b => referenceBlockLaw c b P)
          {a | ENNReal.ofReal (ε * κ) ≤ winTotal c P a (E a)} + ENNReal.ofReal ε := by
  have := fun b => blockLaw_probability c b P
  have hprob := fun a => P562.nuisanceLaw_probability c P a
  have hker := S13.kernelOrZero_markov (nuisanceLaw c P) (measurable_of_countable _) hprob
  let S : Set (RawChartKey c) := {k | E k.1 (lens c k.2.2.2)}
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  let W : Set (BlockAtoms c) := {a | ENNReal.ofReal (ε * κ) ≤ winTotal c P a (E a)}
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
      exact win_conditional c hc P hP a ha (E a) κ ε hε (hlow a ha hq.1) (not_le.1 hq.2).le
  refine (lintegral_mono_ae hbd).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hQ, lintegral_const,
    measure_univ, mul_one]
  exact add_le_add (measure_union_le _ _) le_rfl

/-- **The nuisance case.** A set of lengths which leaves at most ζ·T_P values of the length of sweep i₀,
given the blocks and the other lengths, has small probability. -/
theorem nuisance_window (hc : c.Separable) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j)
    (hP : Tendsto P atTop atTop) (i₀ : FreeSweep c) (ε : ℝ) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ j in atTop, ∀ E : BlockAtoms c → Lens c → Prop,
      (∀ a l, ∑' m : ℕ, (if E a (Function.update l i₀.1 m) then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (ζ * F05.peelingTime (P j))) →
      completedReferenceLaw c (P j) {k | E k.1 (lens c k.2.2.2)} ≤ ENNReal.ofReal (8 * ε) := by
  have ht := P1757.row_tight c hc P hP1 hP
  obtain ⟨δ, hδ, hshort⟩ := P1509.length_small c hc P hP ht i₀.1 i₀.2 ε hε
  obtain ⟨C, hC, hend⟩ := P1427.endpointLaw_le hδ
  obtain ⟨K, hK⟩ := ht (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨κ, P₀, hκ, hlow⟩ := P1509.lowerMass c hc K
  have hε₁ : 0 < min ε (ε * κ) := lt_min hε (by positivity)
  obtain ⟨η, P₁, hη, hsm⟩ := win_small c hc i₀ _ hε₁
  have hd := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c κ hκ).comp hP))
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨η / (C * (4 * Real.exp 1) ^ 2), by positivity, ?_⟩
  filter_upwards [hshort, hK, hd, hP.eventually_ge_atTop P₀, hP.eventually_ge_atTop P₁]
    with j h0 h1 h2 h4 h5 E hE
  have h3 := hP1 j
  have hP0 : 0 < P j := by linarith
  have hT := peelingTime_pos h3
  set T := F05.peelingTime (P j)
  let A : Set (BlockAtoms c) := {a | (K:ℝ) ≤ P1509.rowSum c (rowsOf c (P j) a)}
  let D : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c (P j) a}
  let E' (a : BlockAtoms c) (l : Lens c) : Prop := E a l ∧ δ * T ≤ (l i₀.1 : ℝ)
  have hnar : ∀ a, Narrow c i₀ (ENNReal.ofReal (C / P j ^ 2))
      (ENNReal.ofReal (η / (C * (4 * Real.exp 1) ^ 2) * T)) (E' a) := by
    refine fun a => ⟨fun l hl z => hend _ h3 _ hl.2 z, fun l => ?_⟩
    refine le_trans (ENNReal.tsum_le_tsum fun m => ?_) (hE a l)
    by_cases h : E a (Function.update l i₀.1 m)
    · rw [ite_eq_left h]; split_ifs <;> simp
    · rw [ite_eq_right fun h' => h h'.1]; exact zero_le
  have hsize : ENNReal.ofReal (C / P j ^ 2) * ENNReal.ofReal (η / (C * (4 * Real.exp 1) ^ 2) * T) *
      ENNReal.ofReal (4 * Real.exp 1 * P j) ^ 2 ≤ ENNReal.ofReal (η * T) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  have e3 := win_reference c hc (P j) h3 E' κ ε hε (A ∪ D) (by
    intro a ha hq
    rw [mem_union, not_or] at hq
    exact hlow (P j) h4 h3 a ha (fun b i => (P1509.rowSum_bound c _ b i).trans (not_le.1 hq.1).le)
      (not_le.1 hq.2).le)
  have e4 : (Measure.pi fun b => referenceBlockLaw c b (P j))
      {a | ENNReal.ofReal (ε * κ) ≤ winTotal c (P j) a (E' a)} ≤ ENNReal.ofReal ε :=
    (measure_mono fun a (ha : _ ≤ _) =>
      (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ha).trans
      ((hsm (P j) h5 h3 _ _ E' hnar hsize).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have e5 := h0 (fun n => (n : ℝ) < δ * T) (count_short T (δ * T) (by positivity))
  have hsub : {k : RawChartKey c | E k.1 (lens c k.2.2.2)} ⊆
      {k | ((k.2.2.2 i₀.1).length : ℝ) < δ * T} ∪ {k | E' k.1 (lens c k.2.2.2)} := by
    intro k hk
    by_cases h : ((k.2.2.2 i₀.1).length : ℝ) < δ * T
    · exact .inl h
    · exact .inr ⟨hk, not_lt.1 h⟩
  calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (4 * ε) + ((ENNReal.ofReal ε + ENNReal.ofReal ε) + ENNReal.ofReal ε +
        ENNReal.ofReal ε) := add_le_add e5 (e3.trans
          (add_le_add (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) e4) le_rfl))
    _ = ENNReal.ofReal (8 * ε) := by
      rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le,
        ← ENNReal.ofReal_add (by positivity) hε.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

end CriticalFK.P1892
