import CriticalFK.P574Selection
import CriticalFK.P574Marginal

/-! L10.12 for the system of the passages. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574

lemma measurableSet_bounded (j : ℕ) (M : ℝ) :
    MeasurableSet {w : S20.TangentRecord | S20.boundedPositions w j M} := by
  simp only [S20.boundedPositions, ofPred_forall]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun a =>
    (measurableSet_le measurable_const (measurable_offsets j b a)).inter
      (measurableSet_le (measurable_offsets j b a) measurable_const)

/-! ### Coherence can be tested at rational times -/

lemma neBot_right (t : ℝ) : (𝓝[Ioi t ∩ range ((↑) : ℚ → ℝ)] t).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  exact ⟨q,⟨h1,q,rfl⟩,by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr h1)]; linarith⟩
lemma neBot_left (t : ℝ) : (𝓝[Iio t ∩ range ((↑) : ℚ → ℝ)] t).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (sub_lt_self t hε)
  exact ⟨q,⟨h2,q,rfl⟩,by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith⟩

lemma value_tendsto_right (w : S20.TangentRecord) (j : ℕ) (b : S21.Bit) {t : ℝ}
    (ht : S20.windowInner j < t) :
    Tendsto (fun s : ℝ => S20.tangentValue w j b false (Real.toNNReal (s - S20.windowInner j)))
      (𝓝[>] t) (𝓝 (S20.tangentValue w j b false (Real.toNNReal (t - S20.windowInner j)))) := by
  simp only [value_right]
  refine tendsto_const_nhds.add ?_
  refine ((coord_cadlag w j b).isRightContinuous _).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · exact ((continuous_real_toNNReal.comp (continuous_sub_right _)).tendsto t).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Real.toNNReal_lt_toNNReal_iff (by have : t < s := hs; linarith)).mpr
      (sub_lt_sub_right hs _)

lemma value_tendsto_left (w : S20.TangentRecord) (j : ℕ) (b : S21.Bit) {t : ℝ}
    (ht : S20.windowInner j < t) :
    Tendsto (fun s : ℝ => S20.tangentValue w j b false (Real.toNNReal (s - S20.windowInner j)))
      (𝓝[<] t) (𝓝 (S20.tangentValue w j b true (Real.toNNReal (t - S20.windowInner j)))) := by
  simp only [value_right, value_left]
  refine tendsto_const_nhds.add ?_
  refine (tendsto_left (coord_cadlag w j b) _).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · exact ((continuous_real_toNNReal.comp (continuous_sub_right _)).tendsto t).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr (sub_lt_sub_right hs _)

lemma coherent_iff (w : S20.TangentRecord) : w.Coherent ↔ (∀ j b, w.windows j b 0 = 0) ∧
    ∀ (j k : ℕ) (b : S21.Bit) (q : ℚ), S20.windowInner j < q → (q : ℝ) < S20.windowOuter j →
      S20.windowInner k < q → (q : ℝ) < S20.windowOuter k →
      S20.tangentValue w j b false (Real.toNNReal (q - S20.windowInner j)) =
        S20.tangentValue w k b false (Real.toNNReal (q - S20.windowInner k)) := by
  constructor
  · intro h
    exact ⟨h.1,fun j k b q h1 h2 h3 h4 => h.2 j k b false q h1 h2 h3 h4⟩
  · rintro ⟨h0,h⟩
    refine ⟨h0,fun j k b left t h1 h2 h3 h4 => ?_⟩
    have hU : Ioo (max (S20.windowInner j) (S20.windowInner k))
        (min (S20.windowOuter j) (S20.windowOuter k)) ∈ 𝓝 t :=
      Ioo_mem_nhds (max_lt h1 h3) (lt_min h2 h4)
    have hq : ∀ s ∈ range ((↑) : ℚ → ℝ), s ∈ Ioo (max (S20.windowInner j) (S20.windowInner k))
        (min (S20.windowOuter j) (S20.windowOuter k)) →
        S20.tangentValue w j b false (Real.toNNReal (s - S20.windowInner j)) =
        S20.tangentValue w k b false (Real.toNNReal (s - S20.windowInner k)) := by
      rintro _ ⟨q,rfl⟩ ⟨hs1,hs2⟩
      exact h j k b q ((le_max_left _ _).trans_lt hs1) (hs2.trans_le (min_le_left _ _))
        ((le_max_right _ _).trans_lt hs1) (hs2.trans_le (min_le_right _ _))
    cases left with
    | false =>
      have := neBot_right t
      have hm : 𝓝[Ioi t ∩ range ((↑) : ℚ → ℝ)] t ≤ 𝓝[>] t :=
        nhdsWithin_mono _ inter_subset_left
      refine tendsto_nhds_unique_of_eventuallyEq ((value_tendsto_right w j b h1).mono_left hm)
        ((value_tendsto_right w k b h3).mono_left hm) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with s hs hs'
      exact hq s hs.2 hs'
    | true =>
      have := neBot_left t
      have hm : 𝓝[Iio t ∩ range ((↑) : ℚ → ℝ)] t ≤ 𝓝[<] t :=
        nhdsWithin_mono _ inter_subset_left
      refine tendsto_nhds_unique_of_eventuallyEq ((value_tendsto_left w j b h1).mono_left hm)
        ((value_tendsto_left w k b h3).mono_left hm) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with s hs hs'
      exact hq s hs.2 hs'

lemma measurable_value (j : ℕ) (b : S21.Bit) (t : ℝ≥0) :
    Measurable (fun w : S20.TangentRecord => S20.tangentValue w j b false t) := by
  simp only [value_right]
  exact (measurable_ereal_toReal.comp (measurable_offsets j _ _)).add
    ((EuclideanSpace.proj b.coordinate).continuous.measurable.comp
      ((GMCTilings.CadlagPath.measurable_eval _).comp (measurable_windows j _)))

lemma measurableSet_coherent : MeasurableSet {w : S20.TangentRecord | w.Coherent} := by
  simp only [coherent_iff]
  refine MeasurableSet.inter (s₁ := {w : S20.TangentRecord | ∀ j b, w.windows j b 0 = 0})
    (s₂ := {w : S20.TangentRecord | ∀ (j k : ℕ) (b : S21.Bit) (q : ℚ), S20.windowInner j < q →
      (q : ℝ) < S20.windowOuter j → S20.windowInner k < q → (q : ℝ) < S20.windowOuter k →
      S20.tangentValue w j b false (Real.toNNReal (q - S20.windowInner j)) =
        S20.tangentValue w k b false (Real.toNNReal (q - S20.windowInner k))}) ?_ ?_
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun b =>
      ((GMCTilings.CadlagPath.measurable_eval 0).comp (measurable_windows j b))
        (measurableSet_singleton _)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_value j b _) (measurable_value k b _)

/-- The conclusion of the core clause for one record. -/
def CoreFacts (w : S20.TangentRecord) : Prop :=
  (S20.SingularCore w ∨ S20.FiniteCore w) ∧ (S20.FiniteCore w → w.Coherent ∧
    (∀ j b k, w.offsets j b k ≠ ⊤ ∧ w.offsets j b k ≠ ⊥) ∧
    ∀ b, S20.TangentDip w b ∨ S20.TangentPositive w b)

lemma measurableSet_coreFacts : MeasurableSet {w | CoreFacts w} := by
  have h1 : MeasurableSet {w : S20.TangentRecord | S20.SingularCore w} := by
    simp only [S20.SingularCore, ofPred_forall]
    exact MeasurableSet.iInter fun j => measurable_osc j (measurableSet_singleton _)
  have h2 : MeasurableSet {w : S20.TangentRecord |
      ∀ j b k, w.offsets j b k ≠ ⊤ ∧ w.offsets j b k ≠ ⊥} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun b => MeasurableSet.iInter fun k =>
      (measurable_offsets j b k (measurableSet_singleton _)).compl.inter
        (measurable_offsets j b k (measurableSet_singleton _)).compl
  have h3 : MeasurableSet {w : S20.TangentRecord |
      ∀ b, S20.TangentDip w b ∨ S20.TangentPositive w b} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun b => (measurableSet_dip b).union (measurableSet_positive b)
  have h4 := measurableSet_coherent.inter (h2.inter h3)
  have he : {w | CoreFacts w} = ({w | S20.SingularCore w} ∪ {w | S20.FiniteCore w}) ∩
      ({w | S20.FiniteCore w}ᶜ ∪ ({w | w.Coherent} ∩
        ({w | ∀ j b k, w.offsets j b k ≠ ⊤ ∧ w.offsets j b k ≠ ⊥} ∩
          {w | ∀ b, S20.TangentDip w b ∨ S20.TangentPositive w b}))) := by
    ext w
    simp only [CoreFacts, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [he]
  exact (h1.union measurableSet_finite).inter (measurableSet_finite.compl.union h4)

lemma measurable_localWindow (j : ℕ) :
    Measurable (fun w : S20.TangentRecord => S20.localWindow w j) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.mpr fun b => measurable_pi_iff.mpr fun a =>
      measurable_ereal_toReal.comp (measurable_offsets j b a)
  · refine measurable_pi_iff.mpr fun b => measurable_pi_iff.mpr fun t =>
      measurable_pi_iff.mpr fun a => ?_
    exact (EuclideanSpace.proj a).continuous.measurable.comp
      ((GMCTilings.CadlagPath.measurable_eval _).comp (measurable_windows j b))

/-- The main part of a joint limit is a main tangent limit; without hypotheses. -/
theorem PassageMainMarginal_of : CriticalFK.I01.PassageMainMarginal :=
  mainMarginal_of_lift HelperLiftMarginal_of

theorem L10_12_passages_of (hM : CriticalFK.I01.L10_12_main) :
    CriticalFK.I01.L10_12_passages := by
  have hL := HelperLiftMarginal_of
  intro c buffers s interval _ hs hf φ ν hν a
  set S := I01.passageSystem c buffers s interval φ ν a with hS
  set μ : Measure (I01.MainTangentArray c.moment) := ν.map fun x h a => (x h a).main with hμ
  have hext : I01.IsMainTangentExtraction c buffers s interval φ μ :=
    PassageMainMarginal_of c buffers s interval φ ν hν
  have hP : IsProbabilityMeasure ν := hν.2.1
  have hPμ : IsProbabilityMeasure μ := hext.2.1
  have harr : Measurable (fun (x : I01.PassageArray c.moment) h a => (x h a).main) :=
    continuous_mainArray.measurable
  have hrd : Measurable (fun x : I01.PassageArray c.moment => I01.passageOf (x 0 a)) :=
    measurable_passageOf.comp ((measurable_pi_apply a).comp (measurable_pi_apply 0))
  have hmo : Measurable (S20.PassageObservation.main) := by
    have : Measurable (fun x : S20.PassageObservation => x) := measurable_id
    exact (measurable_comap_iff.mp this).fst
  have hev : ∀ h : ℤ, Measurable (fun w : I01.MainTangentArray c.moment => w h a) := fun h =>
    (measurable_pi_apply a).comp (measurable_pi_apply h)
  have hmain : S.limitLaw.map S20.PassageObservation.main = I01.mainTangentLaw μ 0 a := by
    change (ν.map fun x => I01.passageOf (x 0 a)).map S20.PassageObservation.main =
      (ν.map fun x h a => (x h a).main).map (fun w => w 0 a)
    rw [Measure.map_map hmo hrd, Measure.map_map (hev 0) harr]
    rfl
  have hPl : IsProbabilityMeasure S.limitLaw :=
    (Measure.isProbabilityMeasure_map_iff hrd.aemeasurable).2 hP
  refine ⟨?_, ⟨⟨id, strictMono_id, ?_⟩, ?_, ?_, ?_⟩, hPl, ?_⟩
  · intro j M hM0
    have h := hM.2.1 c buffers s interval φ μ hs hf hext 0 a j M hM0
    have hB : MeasurableSet {w | S20.FiniteCore w ∧ S20.boundedPositions w j M} :=
      measurableSet_finite.inter (measurableSet_bounded j M)
    unfold I01.mainTangentWindowLaw at h
    rw [← hmain, Measure.restrict_map hmo hB, Measure.map_map (measurable_localWindow j) hmo] at h
    exact h
  · change S03.WeakLimit
      (fun n => (S20.typicalLaw c
        (I01.helperExperiment c buffers (s ∘ φ) (interval ∘ φ)) n).map
        (S20.shiftedTangentReading c
          (I01.helperExperiment c buffers (s ∘ φ) (interval ∘ φ)) n)) μ
    have he (n : ℕ) :
        (S20.typicalLaw c (I01.helperExperiment c buffers (s ∘ φ) (interval ∘ φ)) n).map
          (S20.shiftedTangentReading c
            (I01.helperExperiment c buffers (s ∘ φ) (interval ∘ φ)) n) =
          I01.mainShiftLaw c buffers s interval (φ n) := by
      unfold I01.mainShiftLaw
      rw [← typical_marginal hL, Measure.map_map (measurable_of_countable _)
        (measurable_of_countable _)]
      change (S20.typicalLaw c (I01.helperExperiment c buffers s interval) (φ n)).map _ = _
      congr 1
      funext x h a
      change S20.observeTangent (I01.labelPath x.1.1.main) _ _ _ = _
      rw [observe_labelPath]
      rfl
    simpa only [he] using hext.2.2
  · exact (hM.2.2.1 c buffers s interval φ μ hs hf hext).1
  · intro a'
    rw [hmain]
    exact (hM.2.2.1 c buffers s interval φ μ hs hf hext).2.1 a' a
  · exact (hM.2.2.1 c buffers s interval φ μ hs hf hext).2.2
  · have h := hM.2.2.2 c buffers s interval φ μ hs hf hext
    have h' : ∀ᵐ w ∂μ, CoreFacts (w 0 a) := by filter_upwards [h] with w hw using hw 0 a
    have h2 : ∀ᵐ x ∂ν, CoreFacts (x 0 a).main := ae_of_ae_map harr.aemeasurable h'
    change ∀ᵐ x ∂(ν.map fun x => I01.passageOf (x 0 a)), CoreFacts x.main
    exact (ae_map_iff hrd.aemeasurable (hmo measurableSet_coreFacts)).mpr h2

end CriticalFK.P574
