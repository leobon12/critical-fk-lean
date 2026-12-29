import CriticalFK.P1757Sweep

/-! P1757: limit law of the first stage of one reference block (words of the retained sweeps, sizes of
the retained chunks). The size-biased first run is not seen (`P1402.block_sees`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Classical BigOperators
namespace CriticalFK.P1757
open I01 P1298

/-! ### One count -/

def countLaw (τ : ℝ) : Measure ℕ := unit (S13.atomicLaw (S13.positiveCountMass τ))

theorem count_facts {τ : ℝ} (hτ : 1 < τ) :
    IsFiniteMeasure (S13.atomicLaw (S13.positiveCountMass τ)) ∧
      S13.atomicLaw (S13.positiveCountMass τ) univ ≠ 0 := by
  refine ⟨⟨by rw [P309.atomicLaw_univ]
              exact (P1431.count_upper τ hτ.le).trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [P309.atomicLaw_univ]
  intro h0
  have := P1405.one_le_count hτ
  rw [h0, mul_zero] at this
  exact not_lt.2 this one_pos

theorem countLaw_probability {τ : ℝ} (hτ : 1 < τ) : IsProbabilityMeasure (countLaw τ) := by
  have := (count_facts hτ).1
  exact unit_probability _ (count_facts hτ).2

/-- The number of steps of the word of a sweep. -/
theorem word_length (P : ℝ) : (wordLaw P).map List.length = countLaw (F05.peelingTime P) := by
  have hm : Measurable (List.length : List S08.RawMove → ℕ) := measurable_of_countable _
  rw [wordLaw, ← unit_map _ hm, countLaw]
  congr 1
  refine Measure.ext_of_singleton fun n => ?_
  rw [Measure.map_apply hm (measurableSet_singleton n), P1402.atomic_apply, P1402.atomic_apply]
  have h := P1431.word_sum fun k => if k = n then S13.positiveCountMass (F05.peelingTime P) k else 0
  refine Eq.trans (tsum_congr fun w => ?_) (h.trans (tsum_congr fun k => by
    by_cases hk : k = n <;> simp [hk]))
  by_cases hw : w.length = n <;> simp [hw, sweepMass]

theorem peeling_onto (τ : ℝ) (h : F05.peelingTime 3 ≤ τ) : ∃ Q : ℝ, 3 ≤ Q ∧ F05.peelingTime Q = τ := by
  have hc : ContinuousOn F05.peelingTime (Ici 3) := by
    unfold F05.peelingTime
    refine ContinuousOn.div (by fun_prop) (Real.continuousOn_log.mono fun x hx => ?_) fun x hx => ?_
    · have : (3:ℝ) ≤ x := hx
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · have : (3:ℝ) ≤ x := hx
      exact (Real.log_pos (by linarith)).ne'
  obtain ⟨B, hB⟩ := (P33.tendsto_peelingTime.eventually_ge_atTop τ).exists_forall_of_atTop
  obtain ⟨Q, hQ, e⟩ := (isPreconnected_Icc (a := (3:ℝ)) (b := max 3 B)).intermediate_value
    (left_mem_Icc.2 (le_max_left _ _)) (right_mem_Icc.2 (le_max_left _ _))
    (hc.mono fun x hx => hx.1) ⟨h, hB _ (le_max_right _ _)⟩
  exact ⟨Q, hQ.1, e⟩

theorem peeling_le {Q : ℝ} (hQ : 3 ≤ Q) : F05.peelingTime Q ≤ Real.pi ^ 2 / 2 * Q := by
  have h1 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hQ
  unfold F05.peelingTime
  exact div_le_self (by positivity) h1

/-- **Limit law of one count.** -/
theorem count_limit (τ : ℕ → ℝ) (hτ1 : ∀ j, 1 < τ j) (hτ : Tendsto τ atTop atTop) :
    ∃ R : Measure ℝ, IsProbabilityMeasure R ∧
      S03.WeakLimit (fun j => (countLaw (τ j)).map fun n : ℕ => (n : ℝ) / τ j) R := by
  have hQ : ∀ j, ∃ Q : ℝ, 3 ≤ Q ∧ (F05.peelingTime 3 ≤ τ j → F05.peelingTime Q = τ j) ∧
      (F05.peelingTime 3 ≤ τ j ∨ Q = 3) := fun j => by
    by_cases h : F05.peelingTime 3 ≤ τ j
    · obtain ⟨Q, h1, h2⟩ := peeling_onto _ h
      exact ⟨Q, h1, fun _ => h2, .inl h⟩
    · exact ⟨3, le_rfl, fun h' => (h h').elim, .inr rfl⟩
  choose Q hQ3 hQe _ using hQ
  have hQt : Tendsto Q atTop atTop := by
    have h1 : Tendsto (fun j => (Real.pi ^ 2 / 2)⁻¹ * τ j) atTop atTop :=
      hτ.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hτ.eventually_ge_atTop (F05.peelingTime 3)] with j hj
    rw [inv_mul_le_iff₀ (by positivity), ← hQe j hj]
    exact peeling_le (hQ3 j)
  obtain ⟨R, hR, hl⟩ := sweep_limit Q (fun j => by linarith [hQ3 j]) hQt
  have h1 := P1298.weak_map hl Prod.fst (continuous_fst (X := ℝ) (Y := (ℝ × ℝ) × S12.SidePath)) measurable_fst
  have hp := fun j => countLaw_probability (hτ1 j)
  refine ⟨R.map Prod.fst, (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hR,
    fun j => inferInstance, h1.2.1, fun f => (h1.2.2 f).congr' ?_⟩
  filter_upwards [hτ.eventually_ge_atTop (F05.peelingTime 3)] with j hj
  have e : ((wordLaw (Q j)).map (readW (Q j))).map Prod.fst =
      (countLaw (τ j)).map fun n : ℕ => (n : ℝ) / τ j := by
    rw [Measure.map_map measurable_fst (readW_measurable _), ← hQe j hj, ← word_length,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  rw [e]

/-! ### All words and counts of a block -/

abbrev FirstRead (s t : ℕ) := (Fin s → SweepRead) × (Fin t → ℝ)

variable (c : FiniteChartCode) (b : Fin c.blocks)

abbrev RawOf := ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length

def wordsOf (a : RawOf c b) : (Fin (compiledLayout c b).sweeps.length → List S08.RawMove) ×
    (Fin (compiledLayout c b).chunks.length → ℕ) := (P1405.rawWord a, a.2.1)

/-- Reading of the first stage: durations, endpoints, paths, sizes. -/
def firstRead (P : ℝ) (a : RawOf c b) :
    FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length :=
  (fun i => readW P (P1405.rawWord a i), fun j => (a.2.1 j : ℝ) / P)

theorem unit_atom {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] (w : A → ℝ≥0∞) (a : A) :
    unit (S13.atomicLaw w) {a} = (∑' x, w x)⁻¹ * w a := by
  rw [unit, Measure.smul_apply, smul_eq_mul, P309.atomicLaw_univ]
  congr 1
  exact Measure.sum_smul_dirac_singleton

theorem firstLaw_unit (P : ℝ) (hP : 1 < P) : S13.firstLaw (chartReferenceRecipe c b) P =
    unit (S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)) := by
  change S13.normalizeOr _ (S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)) = _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨block_mass_ne_zero c b P hP,
    (P562.block_total_lt_top raw_law _ P hP).ne⟩)]
  rfl

theorem words_law (P : ℝ) (hP : 1 < P) :
    (S13.firstLaw (chartReferenceRecipe c b) P).map (wordsOf c b) =
      (Measure.pi fun _ => wordLaw P).prod (Measure.pi fun _ => countLaw P) := by
  have := fun _ : Fin (compiledLayout c b).sweeps.length => wordLaw_probability hP
  have := fun _ : Fin (compiledLayout c b).chunks.length => countLaw_probability hP
  have hP0 : 0 < P := by linarith
  let s := (compiledLayout c b).sweeps.length
  let t := (compiledLayout c b).chunks.length
  let A := ∑' w, sweepMass P w
  let B := ∑' n, S13.positiveCountMass P n
  have hA0 : A ≠ 0 := by have := (wordLaw_facts hP).2; rwa [P309.atomicLaw_univ] at this
  have hA1 : A ≠ ∞ := sweepMass_total hP
  have hB0 : B ≠ 0 := by have := (count_facts hP).2; rwa [P309.atomicLaw_univ] at this
  have htot : S13.atomicLaw (P1402.blockMass (compiledLayout c b) P) univ = A ^ s * B ^ t := by
    rw [P1402.block_total, P309.atomicLaw_univ]
    have h := P1405.raw_product s t P (fun _ _ => 1) (fun _ _ => 1)
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h
    exact h
  refine Measure.ext_of_singleton fun z => ?_
  obtain ⟨w, n⟩ := z
  have hz : ({(w, n)} : Set ((Fin s → List S08.RawMove) × (Fin t → ℕ))) = {w} ×ˢ {n} := by
    ext x; simp [Prod.ext_iff]
  have e1 : (Measure.pi fun _ : Fin s => wordLaw P) {w} = (A⁻¹) ^ s * ∏ i, sweepMass P (w i) := by
    rw [Measure.pi_singleton]
    simp only [wordLaw, unit_atom]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e2 : (Measure.pi fun _ : Fin t => countLaw P) {n} =
      (B⁻¹) ^ t * ∏ j, S13.positiveCountMass P (n j) := by
    rw [Measure.pi_singleton]
    simp only [countLaw, unit_atom]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsee := P1402.block_sees (compiledLayout c b) P (wordsOf c b ⁻¹' {(w, n)}) (by
    intro a a' h1 h2 h3
    have : wordsOf c b a' = wordsOf c b a := by
      refine Prod.ext ?_ h2.symm
      funext i
      change P1405.rawWord a' i = P1405.rawWord a i
      unfold P1405.rawWord
      rw [h1]
    change wordsOf c b a' = _
    rw [this]; exact h3)
  have hmass : S13.atomicLaw (P1402.blockMass (compiledLayout c b) P) (wordsOf c b ⁻¹' {(w, n)}) =
      (∏ i, sweepMass P (w i)) * ∏ j, S13.positiveCountMass P (n j) := by
    rw [hsee, P1402.atomic_apply]
    have h := P1405.raw_product s t P (fun i x => if x = w i then 1 else 0)
      (fun j x => if x = n j then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul, tsum_ite_eq] at h
    refine Eq.trans (tsum_congr fun a => ?_) h
    by_cases ha : wordsOf c b a = (w, n)
    · rw [ite_eq_left (show a ∈ wordsOf c b ⁻¹' {(w, n)} from ha)]
      have h1 : ∀ i, P1405.rawWord a i = w i := fun i => congrFun (congrArg Prod.fst ha) i
      have h2 : ∀ j, a.2.1 j = n j := fun j => congrFun (congrArg Prod.snd ha) j
      simp [h1, h2]
    · rw [ite_eq_right (show a ∉ wordsOf c b ⁻¹' {(w, n)} from ha)]
      have h0 : (∏ i, if P1405.rawWord a i = w i then (1:ℝ≥0∞) else 0) *
          (∏ j, if a.2.1 j = n j then (1:ℝ≥0∞) else 0) = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        refine ha (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
        · by_contra hx
          exact h1 (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hx))
        · by_contra hx
          exact h2 (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hx))
      rw [h0, zero_mul]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    firstLaw_unit c b P hP, unit, Measure.smul_apply, smul_eq_mul, htot, hmass, hz,
    Measure.prod_prod, e1, e2, ENNReal.mul_inv (.inl (pow_ne_zero _ hA0))
      (.inl (ENNReal.pow_ne_top hA1)), ENNReal.inv_pow, ENNReal.inv_pow]
  ring

theorem weak_prod {X Y : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ℕ → Measure X} {ν : ℕ → Measure Y} {μ₀ : Measure X} {ν₀ : Measure Y}
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : ∀ j, IsProbabilityMeasure (ν j))
    (hμ₀ : IsProbabilityMeasure μ₀) (hν₀ : IsProbabilityMeasure ν₀)
    (h : S03.WeakLimit μ μ₀) (h' : S03.WeakLimit ν ν₀) :
    S03.WeakLimit (fun j => (μ j).prod (ν j)) (μ₀.prod ν₀) := by
  have h1 := weak_tendsto μ μ₀ hμ hμ₀ h
  have h2 := weak_tendsto ν ν₀ hν hν₀ h'
  have h3 := (ProbabilityMeasure.continuous_prod.tendsto
    (bundled μ₀ hμ₀, bundled ν₀ hν₀)).comp (h1.prodMk_nhds h2)
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3 f
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_prod] at h4
  exact h4

/-- **Limit law of the first stage.** -/
theorem first_limit (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) :
    ∃ ν : Measure (FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length),
      IsProbabilityMeasure ν ∧ S03.WeakLimit
        (fun j => (S13.firstLaw (chartReferenceRecipe c b) (P j)).map (firstRead c b (P j))) ν := by
  obtain ⟨R, hR, hRl⟩ := sweep_limit P hP1 hP
  obtain ⟨S, hS, hSl⟩ := count_limit P hP1 hP
  have hw := fun j => wordLaw_probability (hP1 j)
  have hc := fun j => countLaw_probability (hP1 j)
  have hw' := fun j => (Measure.isProbabilityMeasure_map_iff
    (readW_measurable (P j)).aemeasurable (μ := wordLaw (P j))).2 (hw j)
  have hcm := fun j => measurable_of_countable fun n : ℕ => (n : ℝ) / P j
  have hc' := fun j => (Measure.isProbabilityMeasure_map_iff
    (hcm j).aemeasurable (μ := countLaw (P j))).2 (hc j)
  have l1 := P1429.weak_pi (n := (compiledLayout c b).sweeps.length)
    (fun j _ => (wordLaw (P j)).map (readW (P j))) (fun _ => R) (fun _ => hRl)
    (fun _ => by rw [measure_univ]; exact one_ne_zero)
  have l2 := P1429.weak_pi (n := (compiledLayout c b).chunks.length)
    (fun j _ => (countLaw (P j)).map fun n : ℕ => (n : ℝ) / P j) (fun _ => S) (fun _ => hSl)
    (fun _ => by rw [measure_univ]; exact one_ne_zero)
  refine ⟨(Measure.pi fun _ => R).prod (Measure.pi fun _ => S), inferInstance, ?_⟩
  · have l3 := weak_prod (fun j => inferInstance) (fun j => inferInstance) inferInstance
      inferInstance l1 l2
    convert l3 using 2 with j
    have hf : firstRead c b (P j) = (Prod.map (fun w i => readW (P j) (w i))
        (fun n i => ((n i : ℕ) : ℝ) / P j)) ∘ wordsOf c b := rfl
    rw [hf, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      words_law c b _ (hP1 j), ← Measure.map_prod_map _ _ (measurable_of_countable _)
        (measurable_of_countable _)]
    congr 1
    · exact Measure.pi_map_pi fun _ => (readW_measurable (P j)).aemeasurable
    · exact Measure.pi_map_pi fun _ => (hcm j).aemeasurable

end CriticalFK.P1757
