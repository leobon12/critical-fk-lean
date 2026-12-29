import CriticalFK.P1796Hole
import CriticalFK.P1796Room
import CriticalFK.P1629Compiler

/-! P1796: `P1629.Gap13`: at exactly n edges the discrepancies of a stable chart spread out. Outside of a small mass one of finitely many
holes is there (`hole_ae`), and for each of them the relation is rare (`holed_rare`). -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1796
open I01 P1629 P594

/-- Hole number `i` with window. -/
def slot (i : ℕ) : S12.Address × ℕ := (Encodable.decode i).getD ([], 0)

theorem slot_encode (q : S12.Address × ℕ) : slot (Encodable.encode q) = q := by rw [slot, Encodable.encodek]; rfl

theorem exactSpread (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (g : ∀ (c : FiniteChartCode) (bound : ℕ) (γ : IntVec c.key.schema.chunks), γ ≠ 0 → ∀ (κ : ℤ) (l : S12.Address) (M : ℝ), 1 < M →
      Tendsto (fun n : ℕ => ((exactPalmLaw n (unitScale n)).prod mosaicMarkLaw) (Holed c bound γ κ l M (unitScale n))) atTop (𝓝 0)) :
    ExactSpread := by
  intro Ω _ p n hp _ c bound γ κ hγ
  have pp : IsProbabilityMeasure p.law := hp.2.2.2.1.1
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hf : ∀ j, Measurable (p.finite j) := fun j => (hp.2.2.1 j).1
  have hφ : ∀ j, Measurable (Prod.map (p.finite j) id : Ω × MosaicMarks → PalmSample × MosaicMarks) := fun j => (hf j).prodMap measurable_id
  set μ := p.law.prod mosaicMarkLaw with hμ
  -- the samples of size number `j` with hole number `i`
  let U : ℕ → ℕ → Set (PalmSample × MosaicMarks) := fun i j => P1158.holeEvent (bare c) bound (p.scale j) (slot i).1 ∩
    {w | ((((slot i).2 : ℝ) + 2)⁻¹ ≤ (diskPerimeter (slot i).1 w.1 : ℝ) / p.scale j ∧ (diskPerimeter (slot i).1 w.1 : ℝ) / p.scale j ≤ ((slot i).2 : ℝ) + 2)}
  have hU : ∀ i j, MeasurableSet (U i j) := fun i j => (P1158.holeEvent_measurable _ _ _ _).inter (window_measurable _ _ _)
  have hS : MeasurableSet (stableChartEvent p c bound) := by
    have : stableChartEvent p c bound = ⋃ N, ⋂ j ≥ N, finiteChartEvent p c bound j := by
      ext z; simp [stableChartEvent, eventually_atTop]
    rw [this]
    exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p c bound j (hf j)
  have hfin : IsFiniteMeasure (μ.restrict (stableChartEvent p c bound)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    refine (measure_mono (t := univ ×ˢ {m | boundedChartMarks c bound m}) fun z hz => ?_).trans_lt ?_
    · obtain ⟨j, hj⟩ := (hz : ∀ᶠ j in atTop, _).exists
      exact ⟨trivial, hj.1⟩
    · rw [hμ, Measure.prod_prod, measure_univ, one_mul]
      exact P1302.boundedMarks_finite c bound
  -- each hole
  have h0 : ∀ i, (1:ℝ) < ((slot i).2 : ℝ) + 2 := fun i => by
    have : (0:ℝ) ≤ (slot i).2 := Nat.cast_nonneg _
    linarith
  have hone : ∀ i, Tendsto (fun j => μ (Prod.map (p.finite j) id ⁻¹'
      Holed (bare c) bound γ κ (slot i).1 (((slot i).2 : ℝ) + 2) (p.scale j))) atTop (𝓝 0) := by
    intro i
    refine ((g (bare c) bound γ hγ κ (slot i).1 (((slot i).2 : ℝ) + 2) (h0 i)).comp hp.1).congr fun j => ?_
    have e : (exactPalmLaw (n j) (p.scale j)).prod mosaicMarkLaw = μ.map (Prod.map (p.finite j) id) := by
      rw [← (hp.2.2.1 j).2, hμ, ← Measure.map_prod_map _ _ (hf j) measurable_id, Measure.map_id]
    have e' : p.scale j = unitScale (n j) := congrFun hp.2.1 j
    have k : ∀ S : Set (PalmSample × MosaicMarks), MeasurableSet S →
        ((exactPalmLaw (n j) (p.scale j)).prod mosaicMarkLaw) S = μ (Prod.map (p.finite j) id ⁻¹' S) := fun S hS => by
      rw [e, Measure.map_apply (hφ j) hS]
    rw [e'] at k ⊢
    exact k _ holed_measurable
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK⟩ := P1302.uniform_of_ae (μ.restrict (stableChartEvent p c bound))
    (fun K j => ⋂ i ∈ Finset.range (K + 1), (Prod.map (p.finite j) id ⁻¹' U i j)ᶜ)
    (fun K j => Finset.measurableSet_biInter _ fun i _ => (hφ j (hU i j)).compl)
    (fun K j => biInter_subset_biInter_left fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans (Nat.lt_succ_self _))))
    (by
      rw [ae_restrict_iff' hS]
      filter_upwards [hole_ae h1 h3 hp c bound] with z hz hzS
      obtain ⟨l, M, h⟩ := hz hzS
      refine ⟨Encodable.encode (l, M), h.mono fun j hj hn => ?_⟩
      have h5 := mem_iInter₂.1 hn (Encodable.encode (l, M)) (Finset.mem_range.2 (Nat.lt_succ_self _))
      refine h5 ?_
      change _ ∈ P1158.holeEvent _ _ _ (slot _).1 ∩ _
      rw [slot_encode]
      exact hj) hε2
  have hsum := tendsto_finsetSum (Finset.range (K + 1)) fun i _ => hone i
  rw [Finset.sum_const_zero] at hsum
  filter_upwards [hK, ENNReal.tendsto_nhds_zero.1 hsum _ hε2] with j k1 k2
  rw [Measure.restrict_apply (Finset.measurableSet_biInter _ fun i _ => (hφ j (hU i j)).compl)] at k1
  refine le_trans ((measure_mono ?_).trans (measure_union_le _ _)) ((add_le_add k1 ((measure_biUnion_finset_le _ _).trans k2)).trans
    (ENNReal.add_halves ε).le)
  rintro z ⟨z1, z2⟩
  by_cases h : ∃ i ∈ Finset.range (K + 1), Prod.map (p.finite j) id z ∈ U i j
  · obtain ⟨i, hi, h⟩ := h
    exact .inr (mem_iUnion₂.2 ⟨i, hi, h.1, h.2, z2⟩)
  · refine .inl ⟨mem_iInter₂.2 fun i hi hn => h ⟨i, hi, hn⟩, z1⟩

/-- **`P1629.Gap13`.** -/
theorem Gap13_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1629.Gap13 :=
  fun q1 q2 q3 q4 q5 q6 q7 hc hs => exactSpread h1 h3 fun c bound γ hγ κ l _ hM => holed_rare q1 q2 q3 q4 q5 q6 q7 hc hs c bound γ hγ κ l hM

end CriticalFK.P1796
#print axioms CriticalFK.P1796.Gap13_of
