import CriticalFK.P52DomLimits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem inMeasure_congr_ae_eventually {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℝ → Ω → ℝ} {M : Ω → ℝ}
    (hm : ∀ ε, AEMeasurable (X ε) P) (HY : TendstoInMeasure P Y (𝓝[>] 0) M)
    (he : ∀ᵐ ω ∂P, ∀ᶠ ε in 𝓝[>] (0 : ℝ), X ε ω = Y ε ω) :
    TendstoInMeasure P X (𝓝[>] 0) M := by
  apply P42.inMeasure_of_subseq hm
  intro a ha
  obtain ⟨ns, hns, hn⟩ := (HY.comp ha).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hn, he] with ω hn he
  exact hn.congr' (((ha.comp hns.tendsto_atTop).eventually he).mono fun n hn => hn.symm)

theorem inMeasure_dom_ae_eventually {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℝ → Ω → ℝ}
    (hm : ∀ ε, AEMeasurable (X ε) P) (HY : TendstoInMeasure P Y (𝓝[>] 0) (fun _ => 0))
    (he : ∀ᵐ ω ∂P, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |X ε ω| ≤ |Y ε ω|) :
    TendstoInMeasure P X (𝓝[>] 0) (fun _ => 0) := by
  apply P42.inMeasure_of_subseq hm
  intro a ha
  obtain ⟨ns, hns, hn⟩ := (HY.comp ha).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hn, he] with ω hn he
  apply squeeze_zero_norm'
    (by simpa only [Real.norm_eq_abs, Function.comp_def] using (ha.comp hns.tendsto_atTop).eventually he)
  simpa only [abs_zero, Function.comp_def] using hn.abs

theorem exists_real_tail {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hm : Measurable Y)
    {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, P {ω | (n : ℝ) < |Y ω|} ≤ ENNReal.ofReal η := by
  let A := fun n : ℕ => {ω | (n : ℝ) < |Y ω|}
  have he : ⋂ n, A n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_gt |Y ω|
    exact (not_lt_of_gt hn) (mem_iInter.mp hω n)
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun n => (measurableSet_lt measurable_const hm.abs).nullMeasurableSet)
    (show Antitone A from fun n m hnm ω hω => by
      change (n : ℝ) < |Y ω|
      exact lt_of_le_of_lt (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) hω)
    ⟨0, measure_ne_top P _⟩
  rw [he, measure_empty] at ht
  exact ((ENNReal.tendsto_nhds_zero.1 ht) _ (ENNReal.ofReal_pos.mpr hη)).exists

theorem tight_of_inMeasure {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : Measurable Y) (H : TendstoInMeasure P X (𝓝[>] 0) Y) : TightAtZero P X := by
  intro η hη
  obtain ⟨n, hn⟩ := exists_real_tail (P := P) hm (half_pos hη)
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  have ht := (tendstoInMeasure_iff_norm.1 H) 1 zero_lt_one
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 ht) _ (ENNReal.ofReal_pos.mpr (half_pos hη))]
    with ε he
  have hs : {ω | (n : ℝ) + 1 < |X ε ω|} ⊆
      {ω | 1 ≤ ‖X ε ω - Y ω‖} ∪ {ω | (n : ℝ) < |Y ω|} := by
    intro ω hω
    change (n : ℝ) + 1 < |X ε ω| at hω
    by_contra hh
    simp only [mem_union, mem_setOf_eq, not_or, not_le, not_lt, Real.norm_eq_abs] at hh
    have hb := abs_add_le (X ε ω - Y ω) (Y ω)
    rw [sub_add_cancel] at hb
    linarith
  apply (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add he hn).trans_eq ?_))
  rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

theorem tight_dom_ae_eventually {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℝ → Ω → ℝ} {M : Ω → ℝ}
    (hX : ∀ ε, Measurable (X ε)) (hY : ∀ ε, Measurable (Y ε)) (hM : Measurable M)
    (HY : TendstoInMeasure P Y (𝓝[>] 0) M)
    (hb : ∀ᵐ ω ∂P, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |X ε ω| ≤ Y ε ω) : TightAtZero P X := by
  let E := fun ε ω => max 0 (|X ε ω| - Y ε ω)
  have he : TendstoInMeasure P E (𝓝[>] 0) (fun _ => 0) := by
    apply P59.inMeasure_of_ae (fun ε => (measurable_const.max ((hX ε).abs.sub (hY ε))).aemeasurable)
    exact hb.mono fun ω hω => tendsto_const_nhds.congr'
      (hω.mono fun ε hε => (max_eq_left (sub_nonpos.mpr hε)).symm)
  have ht : TightAtZero P (fun ε ω => Y ε ω + E ε ω) := by
    apply tight_of_inMeasure hM
    simpa only [add_zero] using P59.inMeasure_add HY he
  intro η hη
  obtain ⟨C, hC, hc⟩ := ht η hη
  refine ⟨C, hC, hc.mono fun ε hε => (measure_mono ?_).trans hε⟩
  intro ω hω
  have hb : |X ε ω| ≤ Y ε ω + E ε ω := by
    have := le_max_right (0 : ℝ) (|X ε ω| - Y ε ω)
    dsimp [E]
    linarith
  exact hω.trans_le (hb.trans (le_abs_self _))

#print axioms tight_dom_ae_eventually
end CriticalFK.P52
