import CriticalFK.P1333Means

/-! Every cluster law of the finite records is fixed by the scalar limit law; hence the bounded
continuous means of the whole record are Cauchy. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

/-- Tight laws with only one cluster law have convergent, so Cauchy, bounded means. -/
theorem cauchy_of_unique {E : Type} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [SecondCountableTopology E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → Measure E) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (ht : IsTightMeasureSet (range μ))
    (hu : ∀ (φ ψ : ℕ → ℕ) (R R' : Measure E), Tendsto φ atTop atTop → Tendsto ψ atTop atTop →
      IsProbabilityMeasure R → IsProbabilityMeasure R' →
      S03.WeakLimit (fun k => μ (φ k)) R → S03.WeakLimit (fun k => μ (ψ k)) R' → R = R')
    (f : E →ᵇ ℝ) : CauchySeq fun j => ∫ e, f e ∂μ j := by
  let ν : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, hμ n⟩
  have hK : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  have hsub : ∀ ns : ℕ → ℕ, ∃ R : ProbabilityMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => ν (ns (φ k))) atTop (𝓝 R) := fun ns => by
    obtain ⟨R, -, φ, hφ, h⟩ := hK.tendsto_subseq
      (x := fun n => ν (ns n)) fun n => subset_closure (mem_range_self _)
    exact ⟨R, φ, hφ, h⟩
  have hweak : ∀ (φ : ℕ → ℕ) (R : ProbabilityMeasure E),
      Tendsto (fun k => ν (φ k)) atTop (𝓝 R) → S03.WeakLimit (fun k => μ (φ k)) R := by
    intro φ R h
    have := hμ
    exact ⟨fun _ => inferInstance, inferInstance,
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h⟩
  obtain ⟨R, φ, hφ, hR⟩ := hsub id
  have hlim : Tendsto ν atTop (𝓝 R) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨R', ψ, hψ, hR'⟩ := hsub ns
    have : R' = R := Subtype.ext (hu (fun k => ns (ψ k)) φ R' R (hns.comp hψ.tendsto_atTop)
      hφ.tendsto_atTop R'.2 R.2 (hweak _ _ hR') (hweak _ _ hR))
    exact ⟨ψ, this ▸ hR'⟩
  exact ((hweak id R hlim).2.2 f).cauchySeq

/-- The joint condition on scalars and free paths which survives in every cluster law. -/
def Good (c : FiniteChartCode) (x : P1297.ScalarRecord c × FreePaths c) : Prop :=
  ∀ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then x.2 i = nilPath else
    Rests (duration c x.1 i.val) (endpoints c x.1 i.val) (x.2 i)

theorem good_closed (c : FiniteChartCode) : IsClosed {x | Good c x} := by
  refine IsSeqClosed.isClosed fun x x₀ hx h i => ?_
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 x₀.1) := (continuous_fst.tendsto x₀).comp h
  have h2 : Tendsto (fun n => (x n).2 i) atTop (𝓝 (x₀.2 i)) :=
    (((continuous_apply i).comp continuous_snd).tendsto x₀).comp h
  have hx' := fun n => hx n i
  split_ifs with hi
  · simp only [hi, ite_true] at hx'
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => (hx' n).symm)
  · simp only [hi, ite_false] at hx'
    exact rests_limit (((duration_continuous c i.val).tendsto _).comp h1)
      (((endpoints_continuous c i.val).tendsto _).comp h1) h2 hx'

theorem record_good (c : FiniteChartCode) {P : ℝ} (hP : 1 < P)
    (r : (b : Fin c.blocks) → LocalReading c b)
    (a : BlockAtoms c) (n : NuisanceStage c) (u : Fin c.blocks → BlockSeeds)
    (hn : ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val →
      wordEndpoint (n.2.2 i) = endOf c n.2.1 i.val) :
    Good c (splitRecord c (recordOf c P r ((a,n),u))) := by
  intro i
  split_ifs with hi
  · exact ite_eq_left hi
  · change Rests _ _ (freePaths c _ i)
    have h1 := duration_record c P r ((a,n),u) i hi
    have h2 := endpoints_record c P r ((a,n),u) i.val
    have h3 := freePaths_record c P r ((a,n),u) i hi
    have h4 := word_rests hP (n.2.2 i)
    rw [hn i hi] at h4
    change Rests (duration c (P1297.scalarRecord c _) i.val)
      (endpoints c (P1297.scalarRecord c _) i.val) _
    rw [h1, h2, h3]
    exact h4

theorem nuisance_ends (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) :
    nuisanceLaw c P a {n | ¬ ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val →
      wordEndpoint (n.2.2 i) = endOf c n.2.1 i.val} = 0 := by
  unfold nuisanceLaw S13.normalizeOr
  split_ifs with h0
  · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    refine indicator_of_notMem ?_ _
    simp only [mem_ofPred_eq, not_not]
    intro i _
    simp [wordEndpoint, endOf, firstValue]
  · rw [Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← biUnion_of_singleton {n : NuisanceStage c | _}]
    refine (measure_biUnion_null_iff (to_countable _)).2 fun n hn => ?_
    simp only [mem_ofPred_eq, not_forall] at hn
    obtain ⟨i, hi, hw⟩ := hn
    rw [atomic_singleton, mass_split, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    unfold P1297.sweepWordMass
    rw [ite_eq_right hi]
    exact ite_eq_right hw

theorem finite_good (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) {P : ℝ} (hP : 1 < P)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (completedRecordLaw c P r).map (splitRecord c) {x | Good c x}ᶜ = 0 := by
  have := P1297.completedRecord_probability hB c P r hr
  have hs := (splitRecord_continuous c).measurable
  have hG := (good_closed c).measurableSet.compl
  rw [Measure.map_apply hs hG]
  have h := record_compare hB c P r hr
    ((splitRecord c ⁻¹' {x | Good c x}ᶜ).indicator fun _ => (1:ℝ)) (fun _ => 0)
    (measurable_const.indicator (hs hG)) measurable_const 1
    (fun e => by
      by_cases he : e ∈ splitRecord c ⁻¹' {x | Good c x}ᶜ
      · rw [indicator_of_mem he]; simp
      · rw [indicator_of_notMem he]; simp)
    (fun e => by simp) fun a u => ?_
  · rw [integral_indicator_const _ (hs hG), integral_zero, smul_eq_mul, mul_one] at h
    exact (measureReal_eq_zero_iff).1 h
  · refine integral_congr_ae ?_
    have h1 : ∀ᵐ n ∂nuisanceLaw c P a, ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val →
        wordEndpoint (n.2.2 i) = endOf c n.2.1 i.val := nuisance_ends c P a
    filter_upwards [h1] with n hn
    have hx : recordOf c P r ((a,n),u) ∉ splitRecord c ⁻¹' {x | Good c x}ᶜ :=
      not_not.2 (record_good c hP r a n u hn)
    exact indicator_of_notMem hx _

/-- On good points the damping may be removed. -/
theorem pathTest_tendsto (c : FiniteChartCode) (g : ScalarTest c) (h : WordTests c)
    (x : P1297.ScalarRecord c × FreePaths c) (hx : Good c x) :
    Tendsto (fun m => pathTest c m g h x) atTop (𝓝 (g x.1 * ∏ i, h i (x.2 i))) := by
  refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)
  have hi := hx i
  split_ifs at hi ⊢
  · rw [hi]; exact tendsto_const_nhds
  · rcases lt_or_ge 0 (duration c x.1 i.val) with h0 | h0
    · have := ((P1298.timeCut_tendsto h0).mul_const (h i (x.2 i) - h i nilPath)).const_add
        (h i nilPath)
      rwa [one_mul, add_sub_cancel] at this
    · rw [rests_zero h0 hi, sub_self]
      simp only [mul_zero, add_zero]
      exact tendsto_const_nhds

/-- **One cluster law.** -/
theorem cluster_unique (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) {P : ℕ → ℝ}
    (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (r : ℕ → (b : Fin c.blocks) → LocalReading c b) (hr : ∀ j b, Measurable (r j b))
    (S : Measure (P1297.ScalarRecord c)) (hSp : IsProbabilityMeasure S)
    (hS : S03.WeakLimit (fun j => P1297.scalarRecordLaw c (P j) (r j)) S)
    (φ ψ : ℕ → ℕ) (Q Q' : Measure (P1297.ScalarRecord c × FreePaths c))
    (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (hR : IsProbabilityMeasure Q) (hR' : IsProbabilityMeasure Q')
    (hw : S03.WeakLimit (fun k => (completedRecordLaw c (P (φ k)) (r (φ k))).map
      (splitRecord c)) Q)
    (hw' : S03.WeakLimit (fun k => (completedRecordLaw c (P (ψ k)) (r (ψ k))).map
      (splitRecord c)) Q') : Q = Q' := by
  have hs := (splitRecord_continuous c).measurable
  have hprob : ∀ j, IsProbabilityMeasure ((completedRecordLaw c (P j) (r j)).map
      (splitRecord c)) := fun j => by
    have := P1297.completedRecord_probability hB c (P j) (r j) (hr j)
    exact (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have key : ∀ (φ : ℕ → ℕ) (Q : Measure (P1297.ScalarRecord c × FreePaths c)),
      Tendsto φ atTop atTop → IsProbabilityMeasure Q →
      S03.WeakLimit (fun k => (completedRecordLaw c (P (φ k)) (r (φ k))).map
        (splitRecord c)) Q → ∀ (g : ScalarTest c) (h : WordTests c),
      Tendsto (fun m => ∫ s, limitMean c m g h s ∂S) atTop
        (𝓝 (∫ x, g x.1 * (∏ i, h i (x.2 i)) ∂Q)) := by
    intro φ Q hφ hR hw g h
    have hgood : ∀ᵐ x ∂Q, Good c x := by
      have := P1298.open_le _ Q (fun k => hprob (φ k)) hR hw _ (good_closed c).isOpen_compl 0
        (Eventually.of_forall fun k => (finite_good hB c (hP1 _) (r _) (hr _)).le)
      exact le_antisymm this zero_le
    have hm : ∀ m, ∫ s, limitMean c m g h s ∂S = ∫ x, pathTest c m g h x ∂Q := by
      intro m
      let f : P1297.ScalarRecord c × FreePaths c →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup _ (pathTest_continuous c m g h)
          (testBound c g h) (pathTest_le c m g h)
      refine tendsto_nhds_unique ((test_limit hB c hP1 hP r hr S hSp hS m g h).comp hφ) ?_
      refine (hw.2.2 f).congr fun k => ?_
      exact integral_map hs.aemeasurable f.continuous.measurable.aestronglyMeasurable
    simp only [hm]
    refine tendsto_integral_of_dominated_convergence (fun _ => testBound c g h)
      (fun m => (pathTest_continuous c m g h).measurable.aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun x => pathTest_le c m g h x) ?_
    filter_upwards [hgood] with x hx using pathTest_tendsto c g h x hx
  exact Measure.ext_of_integral_mul_prod_boundedContinuousFunction fun g h =>
    tendsto_nhds_unique (key φ Q hφ hR hw g h) (key ψ Q' hψ hR' hw' g h)

end CriticalFK.P1333
