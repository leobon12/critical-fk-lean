import CriticalFK.P875Plan
import CriticalFK.P551Marks

/-! P876: on the samples of a corrected chart the code is realized outside of a set of
vanishing mass. So a proof for `P875.InMass` may use every property of a realized code. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P876
open I01 P875

variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)

theorem stableEvent_finite [IsProbabilityMeasure p.law] (c : FiniteChartCode) (bound : ℕ) :
    (p.law.prod mosaicMarkLaw) (stableEvent p c bound) ≠ ∞ := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hbox : (Measure.count : Measure (List ℕ))
      (P551.rankBox (mosaicRequests c.key.requests).length bound) < ∞ :=
    Measure.count_apply_lt_top.mpr (P551.rankBox_finite _ _)
  have hm : mosaicMarkLaw
      (Set.univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound) < ∞ := by
    simpa [mosaicMarkLaw, Measure.prod_prod] using hbox
  refine (lt_of_le_of_lt (measure_mono (show stableEvent p c bound ⊆
    Set.univ ×ˢ (Set.univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound) from ?_))
    (by simpa only [Measure.prod_prod, measure_univ, one_mul] using hm)).ne
  intro z hz
  obtain ⟨j, hj⟩ := hz.exists
  exact ⟨Set.mem_univ _, Set.mem_univ _, hj.1.1.1, hj.1.2⟩

theorem realized_inMass (hp : IsMarkedPrimaryExtraction p) {B : ℕ}
    (buffers : S12.PrivateBuffers B ST1.Sphere) : InMass p buffers Realized := by
  intro k _
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  set c := (chartIndex k).1
  set E := stableEvent p c (chartIndex k).2
  let N : ℕ → Set (Ω × MosaicMarks) := fun j =>
    {z | ¬ Realized c (p.finite j z.1) (p.scale j) z.2}
  have hN : ∀ j, MeasurableSet (N j) := fun j => (measurableSet_setOfPred.2
    ((realized_measurable c (p.scale j)).comp
      (((hp.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd))).compl
  let F : ℕ → Set (Ω × MosaicMarks) := fun n => E ∩ ⋃ j ≥ n, N j
  have hE : MeasurableSet E := stableEvent_measurable p hp _ _
  have hF : ∀ n, NullMeasurableSet (F n) (p.law.prod mosaicMarkLaw) := fun n =>
    (hE.inter (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hN j)).nullMeasurableSet
  have hanti : Antitone F := fun a b hab => inter_subset_inter_right _
    (iUnion_mono fun j => iUnion_mono' fun hj => ⟨le_trans hab hj, le_rfl⟩)
  have hlim := tendsto_measure_iInter_atTop hF hanti
    ⟨0, ((measure_mono inter_subset_left).trans_lt (stableEvent_finite p c _).lt_top).ne⟩
  have h0 : ⋂ n, F n = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have hzE : z ∈ E := (mem_iInter.mp hz 0).1
    obtain ⟨n, hn⟩ := eventually_atTop.mp hzE
    obtain ⟨j, hj, hr⟩ := mem_iUnion₂.mp (mem_iInter.mp hz n).2
    exact hr (hn j hj).2
  rw [h0, measure_empty] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun j => measure_mono fun z hz => ?_
  exact ⟨hz.1.1, mem_iUnion₂.mpr ⟨j, le_rfl, hz.2⟩⟩

/-- A property which follows from another one at realized codes. -/
theorem InMass.of_realized (hp : IsMarkedPrimaryExtraction p) {B : ℕ}
    {buffers : S12.PrivateBuffers B ST1.Sphere}
    {Q R : FiniteChartCode → PalmSample → ℝ → MosaicMarks → Prop} (hQ : InMass p buffers Q)
    (h : ∀ c x P m, Realized c x P m → Q c x P m → R c x P m) : InMass p buffers R := by
  intro k hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (((realized_inMass p hp buffers).and hQ) k hc) (fun _ => zero_le) fun j => ?_
  exact measure_mono fun z hz => ⟨hz.1, fun hh => hz.2 (h _ _ _ _ hh.1 hh.2)⟩

#print axioms realized_inMass
#print axioms InMass.of_realized

end CriticalFK.P876
