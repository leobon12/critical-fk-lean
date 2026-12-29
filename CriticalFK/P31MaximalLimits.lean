import CriticalFK.P31CadlagMaximal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma maximal_limit_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {u : ℝ}
    (hlim : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun n => X n t ω) atTop (𝓝 (Y t ω)))
    {C : ℝ≥0∞} (hbound : ∀ n, P {ω | ∃ t ≤ T, u < |X n t ω|} ≤ C) :
    P {ω | ∃ t ≤ T, u < |Y t ω|} ≤ C := by
  let E : ℕ → Set Ω := fun n => {ω | ∃ t ≤ T, u < |X n t ω|}
  have hm : Monotone fun K : ℕ => ⋂ n ≥ K, E n := fun a b h =>
    subset_iInter₂ fun n hn => biInter_subset_of_mem (le_trans h hn)
  have hb : P (⋃ K : ℕ, ⋂ n ≥ K, E n) ≤ C := by
    rw [hm.measure_iUnion]
    exact iSup_le fun K => (measure_mono (biInter_subset_of_mem (le_refl K))).trans (hbound K)
  refine (measure_mono_ae ?_).trans hb
  filter_upwards [hlim] with ω hω
  rintro ⟨t, ht, hu⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (((hω t ht).abs).eventually (eventually_gt_nhds hu))
  exact mem_iUnion.2 ⟨K, mem_iInter₂.2 (fun n hn => ⟨t, ht, hK n hn⟩)⟩

lemma cadlag_nullMeasurable_maximal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) {T : ℝ≥0} (hT : 0 < T) (u : ℝ) :
    NullMeasurableSet {ω | ∃ t ≤ T, u < |X t ω|} P := by
  have hp := (cadlag_grid_maximal hX hc hT u (C := ⊤) (fun _ => le_top)).1
  have hn := (cadlag_grid_maximal (fun t => (hX t).neg)
    (hc.mono fun ω h => by
      have hh : IsCadlag (fun t => 0 - X t ω) :=
        (continuous_const.isCadlag : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ))).sub h
      simpa only [Pi.neg_apply, zero_sub] using hh)
    hT u (C := ⊤) (fun _ => le_top)).1
  have he : {ω | ∃ t ≤ T, u < |X t ω|} =
      {ω | ∃ t ≤ T, u < X t ω} ∪ {ω | ∃ t ≤ T, u < -X t ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_union, lt_abs]
    constructor
    · rintro ⟨t, ht, h | h⟩
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr ⟨t, ht, by linarith⟩
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, ht, Or.inl h⟩
      · exact ⟨t, ht, Or.inr (by linarith)⟩
  rw [he]
  exact hp.union hn

end CriticalFK.P31
