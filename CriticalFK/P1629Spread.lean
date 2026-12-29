import CriticalFK.P1629Relations
import CriticalFK.P1158Plan
import CriticalFK.P1335Facts
import CriticalFK.P966ActualMain

/-! P1629: `RingSpread` (P1629Relations) from three statements. `SpreadFree`: random size, one sample of the law `pairLaw P`, no limit. `HoleCoords`: finite;
a new filling of a hole of the chart (`P1158`) does not change the discrepancies. `ExactSpread`: exactly n edges; there the hole takes up the fixed number of
edges, at the cost of a constant factor. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1629
open I01

/-- The chart is there, and a combination of its discrepancies has a fixed value. -/
def Tied (c : FiniteChartCode) (bound : ℕ) (γ : IntVec c.key.schema.chunks) (κ : ℤ) (P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {w | w ∈ P594.rawChart c bound P ∧ (∑ i, γ i * (chartCoordinates c.key w.1 P w.2).e i) + κ = 0}

/-- **Random size.** -/
def SpreadFree : Prop := ∀ (c : FiniteChartCode) (bound : ℕ) (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
  Tendsto (fun P : ℝ => ((pairLaw P).prod mosaicMarkLaw) (Tied c bound γ κ P)) atTop (𝓝 0)

/-- **The discrepancies do not see the inside of a hole.** -/
def HoleCoords : Prop :=
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (l : S12.Address) (m : MosaicMarks) (x x' : PalmSample)
    (D : P1158.ED x) (D' : P1158.ED x') (ρ : P1158.Sd x → P1158.Sd x' → Prop), 1 < P → P1158.Outside x x' D D' ρ → P1158.Tape x x' ρ →
    P1158.HoleDisk l x D → P1158.FanLift l x x' D D' ρ → (x,m) ∈ P1158.holeEvent c bound P l →
    finiteMosaicAdmissible x' P c.key.requests m → (chartCoordinates c.key x' P m).e = (chartCoordinates c.key x P m).e

/-- **Exactly n edges.** -/
def ExactSpread : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (n : ℕ → ℕ), IsUnitPrimaryExtraction n p → HasMosaicLimits p →
    ∀ (c : FiniteChartCode) (bound : ℕ) (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
      Tendsto (fun j => (p.law.prod mosaicMarkLaw) {z | z ∈ stableChartEvent p c bound ∧ (∑ i, γ i * P881.coordE p c z j i) + κ = 0}) atTop (𝓝 0)

theorem ringSpread_of (h : SpreadFree) (h' : ExactSpread) : RingSpread := by
  intro Ω _ p hp c bound γ κ hγ
  rcases hp with hp | ⟨n, hp, hm⟩
  swap
  · exact h' Ω p n hp hm c bound γ κ hγ
  have pp : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hP : Tendsto p.scale atTop atTop := hp.1.1
  -- a sample which is stable is realized at almost every size
  have hB : Tendsto (fun j => (p.law.prod mosaicMarkLaw) {z | (p.finite j z.1, z.2) ∈ Tied c bound γ κ (p.scale j)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((h c bound γ κ hγ).comp hP) (fun _ => zero_le) fun j => ?_
    have hf : Measurable (p.finite j) := (hp.1.2.1 j).2.1
    have e : (pairLaw (p.scale j)).prod mosaicMarkLaw = (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) := by
      rw [← (hp.1.2.1 j).2.2, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
    change _ ≤ ((pairLaw (p.scale j)).prod mosaicMarkLaw) _
    rw [e]
    exact Measure.le_map_apply (hf.prodMap measurable_id).aemeasurable _
  -- the samples which are stable, but not realized at size number `j` or later
  let A : ℕ → Set (Ω × MosaicMarks) := fun N => stableChartEvent p c bound ∩ ⋃ j ≥ N, (finiteChartEvent p c bound j)ᶜ
  have hE : ∀ j, MeasurableSet (finiteChartEvent p c bound j) := fun j => P1115.event_measurable p c bound j (hp.1.2.1 j).2.1
  have hA : Tendsto (fun N => (p.law.prod mosaicMarkLaw) (A N)) atTop (𝓝 0) := by
    have h1 : ∀ N, NullMeasurableSet (A N) (p.law.prod mosaicMarkLaw) := fun N =>
      ((P1630.stable_measurable (.inl hp) c bound).inter (.iUnion fun j => .iUnion fun _ => (hE j).compl)).nullMeasurableSet
    have h2 := tendsto_measure_iInter_atTop h1 (fun N N' hN => inter_subset_inter_right _
      (iUnion_subset fun j => iUnion_subset fun hj => subset_iUnion₂_of_subset j (hN.trans hj) subset_rfl)) ⟨0, ?_⟩
    · rwa [show ⋂ N, A N = ∅ from ?_, measure_empty] at h2
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (mem_iInter.1 hz 0).1
      obtain ⟨j, hj, hn⟩ := mem_iUnion₂.1 (mem_iInter.1 hz N).2
      exact hn (hN j hj)
    · have hb := P966.box_finite hp c bound
      refine ne_top_of_le_ne_top (measure_ne_top (P966.boxLaw p c bound) univ) ?_
      rw [P966.boxLaw, Measure.restrict_apply_univ]
      refine measure_mono fun z hz => ?_
      obtain ⟨j, hj⟩ := (hz.1 : ∀ᶠ j in atTop, _).exists
      exact hj.1
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun j => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro z ⟨h1, h2⟩
  by_cases h3 : z ∈ finiteChartEvent p c bound j
  · exact .inr ⟨h3, h2⟩
  · exact .inl ⟨h1, mem_iUnion₂.2 ⟨j, le_rfl, h3⟩⟩

end CriticalFK.P1629
#print axioms CriticalFK.P1629.ringSpread_of
