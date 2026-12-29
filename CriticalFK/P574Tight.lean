import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Completion

/-! Tightness of a countable family from approximate concentration near one compact set
(Le Cam), and of a single finite measure on a standard Borel metrizable space. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574

lemma compact_union {X ι : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {A : ι → Set X} (hA : ∀ i, IsCompact (A i))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, A i ⊆ Metric.thickening ε K) :
    IsCompact (K ∪ ⋃ i, A i) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro f hf
  have hmem : K ∪ ⋃ i, A i ∈ f := le_principal_iff.mp hf
  by_cases h1 : K ∈ f
  · obtain ⟨x,hx,hxf⟩ := isCompact_iff_ultrafilter_le_nhds.mp hK f (le_principal_iff.mpr h1)
    exact ⟨x,Or.inl hx,hxf⟩
  by_cases h2 : ∃ i, A i ∈ f
  · obtain ⟨i,hi⟩ := h2
    obtain ⟨x,hx,hxf⟩ := isCompact_iff_ultrafilter_le_nhds.mp (hA i) f (le_principal_iff.mpr hi)
    exact ⟨x,Or.inr (mem_iUnion.mpr ⟨i,hx⟩),hxf⟩
  push Not at h2
  have hth : ∀ ε : ℝ, 0 < ε → Metric.thickening ε K ∈ f := by
    intro ε hε
    have hfin : {i | ¬ A i ⊆ Metric.thickening ε K}.Finite := h ε hε
    have hn : (⋃ i ∈ {i | ¬ A i ⊆ Metric.thickening ε K}, A i) ∉ f := by
      rw [Ultrafilter.finite_biUnion_mem_iff hfin]
      rintro ⟨i,_,hi⟩
      exact h2 i hi
    filter_upwards [hmem, Ultrafilter.compl_mem_iff_notMem.mpr hn] with x hx hx'
    rcases hx with hx | hx
    · exact Metric.self_subset_thickening hε K hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_contra hc
      exact hx' (mem_biUnion (show i ∈ {i | ¬ A i ⊆ Metric.thickening ε K} from
        fun hs => hc (hs hi)) hi)
  have hne : K.Nonempty := by
    obtain ⟨x,hx⟩ := f.nonempty_of_mem (hth 1 one_pos)
    obtain ⟨y,hy,_⟩ := Metric.mem_thickening_iff.mp hx
    exact ⟨y,hy⟩
  choose π hπ hd using fun x => hK.exists_infDist_eq_dist hne x
  obtain ⟨a,ha,haf⟩ := isCompact_iff_ultrafilter_le_nhds.mp hK (f.map π)
    (le_principal_iff.mpr (mem_map.mpr (Filter.univ_mem' hπ)))
  refine ⟨a,Or.inl ha,?_⟩
  refine Metric.nhds_basis_ball.ge_iff.mpr fun ε hε => ?_
  have h3 : π ⁻¹' Metric.ball a (ε/2) ∈ f := haf (Metric.ball_mem_nhds a (half_pos hε))
  filter_upwards [h3, hth (ε/2) (half_pos hε)] with x hx hx'
  have h4 : dist x (π x) < ε/2 := by
    rw [← hd x]
    obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp hx'
    exact (Metric.infDist_le_dist_of_mem hy).trans_lt hxy
  have h5 : dist (π x) a < ε/2 := hx
  have := dist_triangle x (π x) a
  exact Metric.mem_ball.mpr (by linarith)

/-- Uniform concentration near compact sets, up to finitely many indices for every
distance, together with tightness of each measure, gives tightness. -/
theorem tight_of_approx {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [Countable ι] (μ : ι → Measure X) (hs : ∀ i, IsTightMeasureSet {μ i})
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in cofinite, μ i (Metric.thickening δ K)ᶜ ≤ ε) :
    IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨K,hK,hKs⟩ := h (ε/2) hε2
  obtain ⟨e,he⟩ := exists_injective_nat ι
  let F : ℕ → Set ι := fun k => {i | ¬ μ i (Metric.thickening (1/((k:ℝ)+1)) K)ᶜ ≤ ε/2}
  have hF : ∀ k, (F k).Finite := fun k => hKs _ (by positivity)
  let P : ι → ℕ → Prop := fun i k => ∀ j ≤ k, i ∉ F j
  let m : ι → ℕ := fun i => Nat.findGreatest (P i) (e i)
  have hone : ∀ i, ∃ C, IsCompact C ∧ μ i Cᶜ ≤ ε/2 := fun i => by
    obtain ⟨C,hC,hc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hs i) _ hε2
    exact ⟨C,hC,hc _ rfl⟩
  choose C hC hCm using hone
  let A : ι → Set X := fun i =>
    if P i 0 then C i ∩ Metric.cthickening (1/((m i:ℝ)+1)) K else C i
  have hA : ∀ i, IsCompact (A i) := by
    intro i
    by_cases hp : P i 0
    · simp only [A, hp, ite_true]
      exact (hC i).inter_right Metric.isClosed_cthickening
    · simpa only [A, hp, ite_false] using hC i
  refine ⟨K ∪ ⋃ i, A i, compact_union hK hA ?_, ?_⟩
  · intro δ hδ
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
    have hfin : ((⋃ j ∈ Finset.range (k+1), F j) ∪ {i | e i < k}).Finite := by
      refine (Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => hF j).union ?_
      exact (Set.finite_lt_nat k).preimage he.injOn
    refine hfin.subset fun i hi => ?_
    by_contra hn
    simp only [mem_union, mem_iUnion, Finset.mem_range, exists_prop, mem_ofPred_eq, not_or,
      not_exists, not_and, not_lt] at hn
    have hp : ∀ j ≤ k, P i j := fun j hj l hl => hn.1 l (by omega)
    apply hi
    change A i ⊆ _
    simp only [A, hp 0 (Nat.zero_le _), ite_true]
    refine inter_subset_right.trans ?_
    refine Metric.cthickening_subset_thickening' hδ ?_ K
    refine lt_of_le_of_lt ?_ hk
    have hm : k ≤ m i := Nat.le_findGreatest hn.2 (hp k le_rfl)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
  · rintro _ ⟨i,rfl⟩
    refine (measure_mono (compl_subset_compl.mpr
      ((subset_iUnion A i).trans subset_union_right))).trans ?_
    by_cases hp : P i 0
    · simp only [A, hp, ite_true, compl_inter]
      have hq : P i (m i) := Nat.findGreatest_spec (P := P i) (Nat.zero_le _) hp
      have h1 : μ i (Metric.thickening (1/((m i:ℝ)+1)) K)ᶜ ≤ ε/2 := by
        have := hq (m i) le_rfl
        simpa only [F, mem_ofPred_eq, not_not] using this
      refine (measure_union_le _ _).trans ((add_le_add (hCm i) ((measure_mono
        (compl_subset_compl.mpr (Metric.thickening_subset_cthickening _ _))).trans h1)).trans ?_)
      rw [ENNReal.add_halves]
    · simp only [A, hp, ite_false]
      exact (hCm i).trans ENNReal.half_le_self

/-- Le Cam: a family which converges along the cofinite filter to a tight law is tight,
if each of its members is. -/
theorem tight_of_tendsto {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι] (μ : ι → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (h : Tendsto μ cofinite (𝓝 ν))
    (hs : ∀ i, IsTightMeasureSet {(μ i : Measure X)}) (hν : IsTightMeasureSet {(ν : Measure X)}) :
    IsTightMeasureSet (range fun i => (μ i : Measure X)) := by
  refine tight_of_approx _ hs fun ε hε => ?_
  by_cases ht : ε = ∞
  · exact ⟨∅, isCompact_empty, fun δ _ => Eventually.of_forall fun i => ht ▸ le_top⟩
  have hε2 : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨K,hK,hKs⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hν _ hε2
  refine ⟨K,hK,fun δ hδ => ?_⟩
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (F := (Metric.thickening δ K)ᶜ) Metric.isOpen_thickening.isClosed_compl
  have hb : (ν : Measure X) (Metric.thickening δ K)ᶜ < ε :=
    ((measure_mono (compl_subset_compl.mpr (Metric.self_subset_thickening hδ K))).trans
      (hKs _ rfl)).trans_lt (ENNReal.half_lt_self hε.ne' ht)
  exact (eventually_lt_of_limsup_lt (hl.trans_lt hb)).mono fun i hi => hi.le

/-- On a standard Borel separable metrizable space every finite measure is tight. -/
theorem tight_singleton {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : IsTightMeasureSet {μ} := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let Y := UniformSpace.Completion X
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let j : X → Y := fun x => (x : UniformSpace.Completion X)
  have hj : Isometry j := UniformSpace.Completion.coe_isometry
  have hjm : Measurable j := hj.continuous.measurable
  have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have hr : MeasurableSet (range j) := by
    rw [← image_univ]
    exact MeasurableSet.univ.image_of_measurable_injOn hjm hj.injective.injOn
  have : IsFiniteMeasure (μ.map j) := inferInstance
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hKr,hK,hKm⟩ := hr.exists_isCompact_lt_add (μ := μ.map j) (measure_ne_top _ _) hε.ne'
  refine ⟨j ⁻¹' K, (hj.isEmbedding.isInducing.isCompact_preimage_iff hKr).mpr hK, ?_⟩
  intro _ hμ
  rw [mem_singleton_iff.mp hμ]
  have h1 : μ.map j Kᶜ = μ (j ⁻¹' K)ᶜ := Measure.map_apply hjm hK.measurableSet.compl
  rw [← h1, measure_compl hK.measurableSet (measure_ne_top _ _), tsub_le_iff_left]
  have h2 : μ.map j univ = μ.map j (range j) := by
    rw [Measure.map_apply hjm MeasurableSet.univ, Measure.map_apply hjm hr]
    congr 1
    ext x
    simp
  rw [h2]
  exact hKm.le

end CriticalFK.P574
