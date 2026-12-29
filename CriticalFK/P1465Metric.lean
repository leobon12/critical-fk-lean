import CriticalFK.P566Core
import CriticalFK.P548Metric
import CriticalFK.P1437

/-! P1465: internal distances of an ordinary extraction in an open set inside a ball are a Borel function of the
field on the ball and the two ends, on one event for all ends; events of the sample hold for the field experiment. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1465
open I01

/-- An open set of the chart as a window of the plane. -/
def win (S : Set prototypeChart.1) (hS : IsOpen S) : Window :=
  ⟨Subtype.val '' S, prototypeChart.1.2.isOpenMap_subtype_val S hS⟩

theorem mem_win {S : Set prototypeChart.1} (hS : IsOpen S) {z : prototypeChart.1} (hz : z ∈ S) :
    z.1 ∈ (win S hS : Set ℂ) := ⟨z, hz, rfl⟩

/-- The internal distance in S, computed from the field on the ball. -/
def localDist (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) {W : Window} (S : Set prototypeChart.1) (hS : IsOpen S)
    (f : Fld W) (p : prototypeChart.1 × prototypeChart.1) : ℝ≥0∞ :=
  if h : p.1 ∈ S ∧ p.2 ∈ S then
    S02.localMetric ξ D (win S hS) (restrictField (win S hS) f) (⟨p.1.1, mem_win hS h.1⟩, ⟨p.2.1, mem_win hS h.2⟩)
  else ∞

theorem localDist_measurable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {W : Window}
    {S : Set prototypeChart.1} (hS : IsOpen S) (hW : win S hS ≤ W) :
    Measurable fun q : Fld W × (prototypeChart.1 × prototypeChart.1) => localDist ξ D S hS q.1 q.2 := by
  have hs : MeasurableSet {q : Fld W × (prototypeChart.1 × prototypeChart.1) | q.2.1 ∈ S ∧ q.2.2 ∈ S} :=
    (hS.measurableSet.preimage measurable_snd.fst).inter (hS.measurableSet.preimage measurable_snd.snd)
  have hM : Measurable fun f : Fld W => S02.localMetric ξ D (win S hS) (restrictField (win S hS) f) :=
    ((P02.L2_10_of.2 ξ D hD).1.measurable _).comp (Lib.N25_2.measurable_restrictField hW)
  have hE := P373.measurable_eval hM
  refine Measurable.dite (s := {q : Fld W × (prototypeChart.1 × prototypeChart.1) | q.2.1 ∈ S ∧ q.2.2 ∈ S})
    (f := fun q => S02.localMetric ξ D (win S hS) (restrictField (win S hS) q.1.1)
      (⟨q.1.2.1.1, mem_win hS q.2.1⟩, ⟨q.1.2.2.1, mem_win hS q.2.2⟩)) (g := fun _ => ∞) ?_ measurable_const hs
  refine hE.comp ((measurable_fst.comp measurable_subtype_coe).prodMk (Measurable.prodMk ?_ ?_))
  · exact (measurable_subtype_coe.comp (measurable_snd.fst.comp measurable_subtype_coe)).subtype_mk
  · exact (measurable_subtype_coe.comp (measurable_snd.snd.comp measurable_subtype_coe)).subtype_mk

theorem localDist_continuousOn (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) {W : Window}
    {S : Set prototypeChart.1} (hS : IsOpen S) (f : Fld W) {y : prototypeChart.1} (hy : y ∈ S) :
    ContinuousOn (fun z => localDist ξ D S hS f (z, y)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : S.domRestrict (fun z => localDist ξ D S hS f (z, y)) = fun z : S =>
      S02.localMetric ξ D (win S hS) (restrictField (win S hS) f) (⟨z.1.1, mem_win hS z.2⟩, ⟨y.1, mem_win hS hy⟩) := by
    funext z
    exact dite_eq_left (⟨z.2, hy⟩ : z.1 ∈ S ∧ y ∈ S)
  rw [h]
  exact (ContinuousMap.continuous _).comp (by fun_prop)

/-- A bound on a dense part of a subset holds on the subset. -/
theorem bound_of_dense (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) {W : Window} {S : Set prototypeChart.1} (hS : IsOpen S)
    (f : Fld W) {y : prototypeChart.1} (hy : y ∈ S) {T N : Set prototypeChart.1} (hT : T ⊆ S) (hN : T ⊆ closure N)
    {e : ℝ≥0∞} (h : ∀ z ∈ N, localDist ξ D S hS f (z, y) ≤ e) : ∀ z ∈ T, localDist ξ D S hS f (z, y) ≤ e := by
  intro z hz
  by_contra hc
  have h1 := ((localDist_continuousOn ξ D hS f hy).continuousAt (hS.mem_nhds (hT hz))).eventually
    (lt_mem_nhds (not_le.1 hc))
  obtain ⟨u, hu, hu'⟩ := (mem_closure_iff_frequently.1 (hN hz)).and_eventually h1 |>.exists
  exact absurd (h u hu) (not_le.2 hu')

theorem internal_ae {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {W : Window} {S : Set prototypeChart.1} (hS : IsOpen S)
    (hW : win S hS ≤ W) : ∀ᵐ ω ∂x.law, ∀ a b : prototypeChart.1,
      P02.internalDistance (x.metric ξ D ω) S a b = localDist ξ D S hS (restrictField W (x.field ω)) (a, b) := by
  have hO : (win S hS : Set ℂ) ⊆ prototypeChart.1 := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hset : {z : prototypeChart.1 | z.1 ∈ (win S hS : Set ℂ)} = S := by
    ext z
    exact ⟨fun ⟨u, hu, he⟩ => Subtype.ext he ▸ hu, mem_win hS⟩
  filter_upwards [P548.ordinary_metric P1437.sphere_area_input hD hx hO] with ω h a b
  by_cases hab : a ∈ S ∧ b ∈ S
  · rw [localDist, dite_eq_left hab, P02.restrictField_restrict hW le_top]
    have h1 := h.2 ⟨a.1, mem_win hS hab.1⟩ ⟨b.1, mem_win hS hab.2⟩
    rw [hset] at h1
    exact h1
  · rw [localDist, dite_eq_right hab]
    refine le_antisymm le_top (le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_)
    exact absurd ⟨h0 ▸ hp 0, h1 ▸ hp 1⟩ hab

/-- Almost sure statements about the sample hold in the field experiment. No normalization is needed. -/
theorem field_ae {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {p : Ω → Prop}
    (h : ∀ᵐ ω ∂x.law, p ω) : ∀ᵐ ω ∂ordinaryFieldLaw x, p ω.1 := by
  have : IsProbabilityMeasure x.law := hx.2.1
  have hl : Measurable x.limit := hx.2.2.2.1
  have : IsFiniteKernel fieldCompanionKernel := by
    rcases P513.companion_cases with h | h
    · infer_instance
    · rw [h]; infer_instance
  rw [P513.fieldLaw_eq x hl]
  have hN : ∀ᵐ ω ∂x.law, ω ∈ (toMeasurable x.law {ω | ¬ p ω})ᶜ := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]; exact h
  filter_upwards [Measure.ae_compProd_of_ae_fst _ (measurableSet_toMeasurable _ _).compl hN] with s hs
  by_contra hc
  exact hs (subset_toMeasurable _ _ hc)

end CriticalFK.P1465
