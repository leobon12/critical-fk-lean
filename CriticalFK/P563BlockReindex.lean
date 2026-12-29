import CriticalFK.P563Reindex

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P563
open I01

theorem weakLimit_pad {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure E} {ν : Measure E} (h : S03.WeakLimit μ ν) (n : ℕ) :
    S03.WeakLimit (fun j => μ (max n j)) ν :=
  ⟨fun j => h.1 (max n j), h.2.1, fun f => pad_tendsto (h.2.2 f) n⟩

theorem stableChartEvent_pad {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (n : ℕ) (c : FiniteChartCode) (bound : ℕ) :
    stableChartEvent (padPrimary p n) c bound = stableChartEvent p c bound := by
  ext z
  exact pad_eventually n (fun j => z ∈ finiteChartEvent p c bound j)

theorem limitChartMeasure_pad {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (n : ℕ) (c : FiniteChartCode) (bound : ℕ) :
    limitChartMeasure (padPrimary p n) c bound = limitChartMeasure p c bound := by
  unfold limitChartMeasure
  rw [stableChartEvent_pad]
  rfl

theorem limitChartJoint_pad {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (n : ℕ) (L : BlockLimits Ω) (c : FiniteChartCode) (bound : ℕ) :
    limitChartJoint (padPrimary p n) L c bound = limitChartJoint p L c bound := by
  unfold limitChartJoint
  rw [limitChartMeasure_pad]
  rfl

theorem blockExtraction_pad {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω) (n : ℕ)
    (h : IsBlockExtraction p F L) :
    IsBlockExtraction (padPrimary p n) (fun j => F (max n j)) L := by
  rcases h with ⟨⟨hprimary, hmosaic⟩, hF, href, hactual⟩
  refine ⟨⟨primary_pad p n hprimary, mosaic_pad p n hmosaic⟩,
    ⟨fun j => hF.1 (max n j), fun j => hF.2 (max n j)⟩, ?_, hactual.1, hactual.2.1, ?_⟩
  · intro c b
    exact ⟨(href c b).1, weakLimit_pad (href c b).2 n⟩
  · intro c bound
    rcases hactual.2.2 c bound with ⟨hset, hfinite, hseq, hweak, hstable⟩
    refine ⟨?_, ?_, fun j => hseq (max n j), ?_, ?_⟩
    · rw [stableChartEvent_pad]
      exact hset
    · rwa [limitChartMeasure_pad]
    · rw [limitChartJoint_pad]
      exact weakLimit_pad hweak n
    · intro A hA
      rw [limitChartMeasure_pad]
      exact weakLimit_pad (hstable A hA) n

end CriticalFK.P563
