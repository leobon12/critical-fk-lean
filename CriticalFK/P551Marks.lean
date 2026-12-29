import CriticalFK.P551Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Measure.Count

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

def rankBox (n bound : ℕ) : Set (List ℕ) :=
  {l | l.length = n ∧ ∀ i ∈ l, i ≤ bound}

theorem rankBox_finite (n bound : ℕ) : (rankBox n bound).Finite := by
  refine ((List.finite_length_eq (Fin (bound+1)) n).image
    (List.map Fin.val)).subset ?_
  intro l hl
  let v : List (Fin (bound+1)) := l.pmap (fun i hi => ⟨i,hi⟩)
    (fun i hi => Nat.lt_succ_of_le (hl.2 i hi))
  refine ⟨v, ?_, ?_⟩
  · simpa [v] using hl.1
  · simp only [v, List.map_pmap, List.pmap_eq_map]
    exact List.map_id l

theorem boundedChartMarks_measurable (c : FiniteChartCode) (bound : ℕ) :
    MeasurableSet {m | boundedChartMarks c bound m} := by
  exact ((measurable_of_countable (fun l : List ℕ =>
    boundedChartMarks c bound (0,l))).comp measurable_snd).setOf

theorem chartMeasure_finite {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    [IsProbabilityMeasure p.law] (c : FiniteChartCode) (bound j : ℕ) :
    IsFiniteMeasure (finiteChartMeasure p c bound j) := by
  have := seeds_probability
  haveI : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hbox : (Measure.count : Measure (List ℕ))
      (rankBox (mosaicRequests c.key.requests).length bound) < ∞ :=
    Measure.count_apply_lt_top.mpr (rankBox_finite _ _)
  have hm : mosaicMarkLaw
      (Set.univ ×ˢ rankBox (mosaicRequests c.key.requests).length bound) < ∞ := by
    simpa [mosaicMarkLaw, Measure.prod_prod] using hbox
  have hbound : (p.law.prod mosaicMarkLaw) (finiteChartEvent p c bound j) < ∞ := by
    apply lt_of_le_of_lt (measure_mono (show finiteChartEvent p c bound j ⊆
      Set.univ ×ˢ (Set.univ ×ˢ rankBox (mosaicRequests c.key.requests).length bound) from ?_))
      (by simpa only [Measure.prod_prod, measure_univ, one_mul] using hm)
    intro z hz
    exact ⟨Set.mem_univ _,Set.mem_univ _,hz.1.1.1,hz.1.2⟩
  exact ⟨by simpa [finiteChartMeasure] using hbound⟩

theorem chartMarking_of_realized
    (hr : ∀ (c : FiniteChartCode) (P : ℝ), Measurable (fun z : PalmSample × MosaicMarks => c.Realized z.1 P z.2)) :
    I01.ChartMarkingFinite := by
  intro Ω _ p hp c bound j
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  refine ⟨?_,chartMeasure_finite p c bound j⟩
  apply MeasurableSet.nullMeasurableSet
  exact ((boundedChartMarks_measurable c bound).preimage measurable_snd).inter
    (((hr c (p.scale j)).comp
      (((hp.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd)).setOf)

end CriticalFK.P551
