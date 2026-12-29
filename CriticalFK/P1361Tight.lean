import CriticalFK.P1361Outline

/-! Tightness of the two scalar inputs to the cut-code mixture. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1361

theorem upper_tail {S : Set (Measure ℝ)} (hS : IsTightMeasureSet S)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ μ ∈ S, μ (Ioi A) ≤ η := by
  obtain ⟨K, hK, hm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS η hη
  obtain ⟨a, ha⟩ := hK.bddAbove
  refine ⟨max 1 a, le_max_left _ _, fun μ hμ => ?_⟩
  exact (measure_mono fun x hx hKx =>
    (not_lt_of_ge ((ha hKx).trans (le_max_right _ _))) hx).trans (hm μ hμ)

theorem disk_tail {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ,
      S03.criticalDisk k {D | A < S03.v k * S03.diskVolume D} ≤ η := by
  have h := P484.volume_limit
  let μ : ℕ → ProbabilityMeasure ℝ := fun k =>
    ⟨S03.scaledVolumeLaw k (S03.v k), by
      have := h.1 k
      exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨S03.inverseExponentialLaw (Real.pi / Real.sqrt 8), h.2.1⟩
  have ht : Tendsto μ atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h.2.2.2.2.2
  obtain ⟨A, hA, htail⟩ := upper_tail (P186.tight_of_tendsto ht) hη
  refine ⟨A, hA, fun k => ?_⟩
  have hk := htail _ (mem_range_self k)
  change S03.scaledVolumeLaw k (S03.v k) (Ioi A) ≤ η at hk
  rw [S03.scaledVolumeLaw, Measure.map_apply Measurable.of_discrete measurableSet_Ioi] at hk
  exact hk

theorem mixedLength_prob : IsProbabilityMeasure S48.mixedLength := by
  obtain ⟨j, Q, hQ, _, hν, _⟩ :=
    (P660.length_coupled tendsto_natCast_atTop_atTop (show (0 : ℝ) < 1 by norm_num) 0).exists
  rw [← hν]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

def IndexWindow (B : ℝ) (K : ℕ) (P : ℝ) (p : ℕ × ℕ) : Prop :=
  K ≤ p.1 ∧ K ≤ p.2 ∧ (p.1 : ℝ) ≤ B * P ∧ (p.2 : ℝ) ≤ B * P

theorem index_tight {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℕ, ∀ᶠ P : ℝ in atTop,
      S09.normalizedFinite (P660.indexLaw P) {p | ¬ IndexWindow B K P p} ≤
        ENNReal.ofReal (2 * δ) := by
  have := mixedLength_prob
  obtain ⟨A, hA, ht⟩ := upper_tail (isTightMeasureSet_singleton (μ := S48.mixedLength))
    (ENNReal.ofReal_pos.mpr hδ)
  have ht' := ht S48.mixedLength (mem_singleton _)
  refine ⟨A + δ, by linarith, fun K => ?_⟩
  apply eventually_iff_seq_eventually.mpr
  intro P hP
  filter_upwards [P660.length_coupled hP hδ K, hP.eventually_gt_atTop 0] with j hj hPj
  obtain ⟨Q, hQ, hfst, hsnd, hbad⟩ := hj
  rw [← hfst, Measure.map_apply measurable_fst .of_discrete]
  have hs : Prod.fst ⁻¹' {p | ¬ IndexWindow (A + δ) K (P j) p} ⊆
      {z | ¬ P660.Close δ K (P j) z.1 z.2} ∪ Prod.snd ⁻¹' Ioi A := by
    intro z hz
    by_cases hc : P660.Close δ K (P j) z.1 z.2
    · right
      by_contra hn
      have hsz : z.2 ≤ A := le_of_not_gt hn
      apply hz
      refine ⟨hc.2.2.1, hc.2.2.2.1, ?_, ?_⟩
      · exact (div_le_iff₀ hPj).mp (by linarith [(abs_lt.mp hc.1).2])
      · exact (div_le_iff₀ hPj).mp (by linarith [(abs_lt.mp hc.2.1).2])
    · exact Or.inl hc
  calc _ ≤ Q ({z | ¬ P660.Close δ K (P j) z.1 z.2} ∪ Prod.snd ⁻¹' Ioi A) := measure_mono hs
    _ ≤ Q {z | ¬ P660.Close δ K (P j) z.1 z.2} + Q (Prod.snd ⁻¹' Ioi A) := measure_union_le _ _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hbad (by
      rw [← Measure.map_apply measurable_snd measurableSet_Ioi, hsnd]; exact ht')
    _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; ring

end CriticalFK.P1361

#print axioms CriticalFK.P1361.disk_tail
#print axioms CriticalFK.P1361.index_tight
