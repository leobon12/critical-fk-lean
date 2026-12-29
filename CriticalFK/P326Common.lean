import CriticalFK.S15StatementsBudgets

/-! P326: U8.5-record, one truncation for the whole catalogue, without hypotheses. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P326

/-! ### One truncation for the whole catalogue -/

/-- A measurable set containing `truncationBad n (n+1)⁻¹`. -/
def big {L Y : Type} (c : S14.AtomCatalogue L Y) (n : ℕ) : Set L :=
  {l | n < c.count l} ∪ ⋃ j : ℕ, ({l | j < c.count l} ∩ {l | c.weight l j < ((n : ℝ≥0∞) + 1)⁻¹})

theorem bad_subset {L Y : Type} (c : S14.AtomCatalogue L Y) (n : ℕ) :
    c.truncationBad n ((n : ℝ≥0∞) + 1)⁻¹ ⊆ big c n := by
  rintro l (h | h)
  · exact Or.inl h
  · right
    unfold S14.AtomCatalogue.minWeight at h
    split_ifs at h with h0
    · exact absurd h (not_lt.mpr (ENNReal.inv_le_one.mpr le_add_self))
    · rw [Finset.inf_lt_iff] at h
      obtain ⟨j, hj, hw⟩ := h
      exact mem_iUnion.mpr ⟨j, Finset.mem_range.mp hj, hw⟩

theorem big_measurable {L Y : Type} [MeasurableSpace L] [MeasurableSpace Y]
    {c : S14.AtomCatalogue L Y} (hc : c.IsMeasurable) (n : ℕ) : MeasurableSet (big c n) := by
  refine (measurableSet_lt measurable_const hc.1).union (MeasurableSet.iUnion fun j => ?_)
  exact (measurableSet_lt measurable_const hc.1).inter
    (measurableSet_lt (hc.2.2 j) measurable_const)

theorem big_antitone {L Y : Type} (c : S14.AtomCatalogue L Y) : Antitone (big c) := by
  intro m n hmn l hl
  rcases hl with h | h
  · exact Or.inl (lt_of_le_of_lt hmn h)
  · obtain ⟨j, hj, hw⟩ := mem_iUnion.mp h
    refine Or.inr (mem_iUnion.mpr ⟨j, hj, show c.weight l j < _ from lt_of_lt_of_le hw ?_⟩)
    exact ENNReal.inv_le_inv.mpr (by gcongr)

theorem not_mem_big {L Y : Type} {c : S14.AtomCatalogue L Y} {l : L} (h : c.ValidAt l) :
    l ∉ ⋂ n, big c n := by
  intro hl
  rw [mem_iInter] at hl
  have hne : (Finset.range (c.count l)).Nonempty := ⟨0, by simpa using h.1⟩
  have hpos : 0 < (Finset.range (c.count l)).inf' hne (c.weight l) := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi => h.2.1 i (Finset.mem_range.mp hi)
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
  rcases hl (max n (c.count l)) with h1 | h1
  · exact absurd (le_max_right n (c.count l)) (not_le.mpr h1)
  · obtain ⟨j, hj, hw⟩ := mem_iUnion.mp h1
    have h2 : (Finset.range (c.count l)).inf' hne (c.weight l) ≤ c.weight l j :=
      Finset.inf'_le _ (Finset.mem_range.mpr hj)
    have h3 : (((max n (c.count l) : ℕ) : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
      refine ENNReal.inv_le_inv.mpr (le_trans ?_ le_self_add)
      exact_mod_cast le_max_left _ _
    exact absurd ((h2.trans_lt hw).trans_le h3) (not_lt.mpr hn.le)

/-- C7.25a in the form used here: one truncation with small exceptional probability. -/
theorem exists_truncation {L Y : Type} [MeasurableSpace L] [MeasurableSpace Y]
    (P : Measure L) [IsProbabilityMeasure P] (c : S14.AtomCatalogue L Y)
    (hc : c.IsMeasurable) (hv : ∀ᵐ x ∂P, c.ValidAt x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ n : ℕ, P (c.truncationBad n ((n : ℝ≥0∞) + 1)⁻¹) < η := by
  have h0 : P (⋂ n, big c n) = 0 := by
    refine measure_mono_null (fun l hl hval => not_mem_big hval hl) (ae_iff.mp hv)
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (big_measurable hc n).nullMeasurableSet) (big_antitone c) ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨n, (measure_mono (bad_subset c n)).trans_lt hn⟩

theorem U8_5_record_common_of : CriticalFK.S15.U8_5_record_common := by
  intro L Y _ _ P _ c ε hc hv _ hε η H hη _
  obtain ⟨n, hn⟩ := exists_truncation P c hc hv (ENNReal.ofReal_pos.mpr hη)
  have hd0 : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
  refine ⟨n, ((n : ℝ≥0∞) + 1)⁻¹, pos_iff_ne_zero.mpr hd0,
    ENNReal.inv_lt_top.mpr (by positivity), hn, ?_⟩
  have h1 : Tendsto (fun l => ENNReal.ofReal (H * ε l) / ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun l => ENNReal.ofReal (H * ε l)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hε.const_mul H)
    simpa using ENNReal.Tendsto.div_const h2 (Or.inr hd0)
  exact eventually_atTop.mp (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))

end CriticalFK.P326
