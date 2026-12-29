import CriticalFK.P1297Plan

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace CriticalFK.P1330
open I01 P1297

/-- Product tightness expressed on a sequence of laws. -/
theorem tight_pair {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] (μ : ℕ → Measure (X × Y))
    (hx : IsTightMeasureSet (range (fun j => (μ j).map Prod.fst)))
    (hy : IsTightMeasureSet (range (fun j => (μ j).map Prod.snd))) :
    IsTightMeasureSet (range μ) := by
  apply IsTightMeasureSet.prodMk
  · convert hx using 1
    ext ν
    simp [Measure.fst]
  · convert hy using 1
    ext ν
    simp [Measure.snd]

/-- Four marginal assertions suffice without discarding any payload coordinate. -/
theorem Gap1_outline
    (hy : OnBlockCharts fun p F _ c => IsTightMeasureSet (range fun j =>
      (scalarRecordLaw c (p.scale j) (F j c)).map (fun e => e.1.1.1)))
    (ht : OnBlockCharts fun p F _ c => IsTightMeasureSet (range fun j =>
      (scalarRecordLaw c (p.scale j) (F j c)).map (fun e => e.1.1.2)))
    (hz : OnBlockCharts fun p F _ c => IsTightMeasureSet (range fun j =>
      (scalarRecordLaw c (p.scale j) (F j c)).map (fun e => e.1.2)))
    (hb : OnBlockCharts fun p F _ c => IsTightMeasureSet (range fun j =>
      (scalarRecordLaw c (p.scale j) (F j c)).map Prod.snd)) : P1297.Gap1 := by
  intro Ω _ p F L hex c hc
  let μ := fun j => scalarRecordLaw c (p.scale j) (F j c)
  apply tight_pair μ
  · apply tight_pair (fun j => (μ j).map Prod.fst)
    · apply tight_pair (fun j => ((μ j).map Prod.fst).map Prod.fst)
      · have h := hy Ω p F L hex c hc
        convert h using 1
        congr 1
        funext j
        rw [Measure.map_map measurable_fst measurable_fst,
          Measure.map_map (measurable_fst.comp measurable_fst) measurable_fst]
        rfl
      · have h := ht Ω p F L hex c hc
        convert h using 1
        congr 1
        funext j
        rw [Measure.map_map measurable_fst measurable_fst,
          Measure.map_map measurable_snd (measurable_fst.comp measurable_fst)]
        rfl
    · simpa only [μ, Measure.map_map measurable_snd measurable_fst,
        Function.comp_def] using hz Ω p F L hex c hc
  · exact hb Ω p F L hex c hc

end CriticalFK.P1330
