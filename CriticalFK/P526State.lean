import CriticalFK.P526Base
import CriticalFK.P513Sphere
import CriticalFK.I01StatementsMetric

/-! P526: the limit state has the critical sphere law; its completed metric is an honest distance. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem state_measurable (x : SpatialData Ω) (hx : IsCommonExtraction x) : Measurable x.state := by
  have hl : Measurable x.limit := hx.1.2.2.2.1
  exact P46.measurable_resampledState.comp (hl.fst.fst.prodMk hl.snd)

/-- The limit state has the critical sphere law: resampling the marks does not change it. -/
theorem state_law (x : SpatialData Ω) (hx : IsCommonExtraction x) :
    x.law.map x.state = (ST2.Pcrit : Measure ST2.State) := by
  have hl : Measurable x.limit := hx.1.2.2.2.1
  have hr : Measurable (fun q : ST2.State × (Fin 3 → ST2.Sphere) => ST2.resampledState q.1 q.2) :=
    P46.measurable_resampledState
  have hf : Measurable (fun y : S09.SphereSample => ST2.resampledState y.1.1 y.2) :=
    hr.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm : Measurable (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      ((q.1.1, q.2), q.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have := P513.resampling.joint_probability
  have h1 : x.law.map x.state = (x.law.map x.limit).map
      (fun y : S09.SphereSample => ST2.resampledState y.1.1 y.2) := by
    rw [Measure.map_map hf hl]; rfl
  rw [h1, hx.1.2.2.2.2.1, P513.sampling_eq, Measure.map_map hf hm]
  have h2 : (fun y : S09.SphereSample => ST2.resampledState y.1.1 y.2) ∘
      (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection => ((q.1.1, q.2), q.1.2)) =
      (fun q : ST2.State × (Fin 3 → ST2.Sphere) => ST2.resampledState q.1 q.2) ∘ Prod.fst := rfl
  rw [h2, ← Measure.map_map hr measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  exact P513.resampling.stationary

/-- Almost sure facts of the critical law hold for the state of the common space. -/
theorem state_ae (x : SpatialData Ω) (hx : IsCommonExtraction x) {Q : ST2.State → Prop}
    (h : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), Q s) : ∀ᵐ ω ∂x.law, Q (x.state ω) := by
  rw [← state_law x hx] at h
  exact ae_of_ae_map (state_measurable x hx).aemeasurable h

theorem isDist_ae (x : SpatialData Ω) (hx : IsCommonExtraction x) (D : ST2.DGMetric)
    (hR : ST2.CompletedMetricRealization ST2.Pcrit D (ST2.criticalMetric D)) :
    ∀ᵐ ω ∂x.law, IsDist (refd x D ω) := by
  filter_upwards [state_ae x hx hR.completion] with ω hω
  obtain ⟨m, _, hd, _⟩ := hω
  refine ⟨fun p => ?_, fun p q hpq => ?_, fun p q => ?_, fun p q r => ?_⟩
  · exact (hd p p).symm.trans (m.dist_self p)
  · exact m.eq_of_dist_eq_zero ((hd p q).trans hpq)
  · exact ((hd p q).symm.trans (m.dist_comm p q)).trans (hd q p)
  · have := m.dist_triangle p q r
    rw [hd, hd, hd] at this
    exact this

end CriticalFK.P526
