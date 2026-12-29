import CriticalFK.P513Ordinary
import CriticalFK.P513Sphere
import CriticalFK.P192Limit
import CriticalFK.P46Pasting
import CriticalFK.P02LocalMetric
import CriticalFK.P02ScalingGeometry
import CriticalFK.P02Restriction
import CriticalFK.I01DefsOrdinary

/-! P546: the metric of an ordinary extraction, read in the prototype chart (the plane without the marks
0 and 1), is almost surely a local length metric (p.18). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open I01

/-- The law of the normalized state of the sampled sphere has the null sets of `Pcrit`. -/
theorem sampling_state_null {N : Set ST2.State} (hN : MeasurableSet N)
    (h0 : (ST2.Pcrit : Measure ST2.State) N = 0) :
    S09.sphereSamplingLaw {y | ST2.resampledState y.1.1 y.2 ∈ N} = 0 := by
  have := P513.resampling.joint_probability
  have hm : Measurable (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      ((q.1.1, q.2), q.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hr : Measurable (fun q : ST2.State × (Fin 3 → ST2.Sphere) => ST2.resampledState q.1 q.2) :=
    P46.measurable_resampledState
  have hr' : Measurable (fun y : S09.SphereSample => ST2.resampledState y.1.1 y.2) :=
    hr.comp (measurable_fst.fst.prodMk measurable_snd)
  have hst : (ST2.stateAndMarks ST2.Pcrit).map (fun q => ST2.resampledState q.1 q.2) =
      (ST2.Pcrit : Measure ST2.State) := P513.resampling.stationary
  have h1 : ST2.stateAndMarks ST2.Pcrit {q | ST2.resampledState q.1 q.2 ∈ N} = 0 := by
    have := Measure.map_apply (μ := ST2.stateAndMarks ST2.Pcrit) hr hN
    rw [hst, h0] at this
    exact this.symm
  have hS : MeasurableSet {y : S09.SphereSample | ST2.resampledState y.1.1 y.2 ∈ N} := hr' hN
  rw [P513.sampling_eq, Measure.map_apply hm hS]
  exact Measure.quasiMeasurePreserving_fst.preimage_null h1

theorem marked_state_null {N : Set ST2.State} (hN : MeasurableSet N)
    (h0 : (ST2.Pcrit : Measure ST2.State) N = 0) :
    S09.sphereMarkedLaw {z | ST2.resampledState z.1.1.1 z.1.2 ∈ N} = 0 := by
  have hr' : Measurable (fun y : S09.SphereSample => ST2.resampledState y.1.1 y.2) :=
    P46.measurable_resampledState.comp (measurable_fst.fst.prodMk measurable_snd)
  have hs : MeasurableSet {z : S09.SphereMarked | ST2.resampledState z.1.1.1 z.1.2 ∈ N} :=
    (hr'.comp measurable_fst) hN
  rw [P192.sphereMarkedLaw_eq, Measure.bind_apply hs P192.measurable_limMark.aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have h1 : ∀ᵐ y ∂S09.sphereSamplingLaw, ¬ ST2.resampledState y.1.1 y.2 ∈ N :=
    measure_eq_zero_iff_ae_notMem.1 (sampling_state_null hN h0)
  filter_upwards [h1] with y hy
  change ((S08.loopCounting y.1.2).prod S08.fairSide).map (fun p => (y, p)) _ = 0
  rw [Measure.map_apply measurable_prodMk_left hs]
  have : (fun p => (y, p)) ⁻¹' {z : S09.SphereMarked | ST2.resampledState z.1.1.1 z.1.2 ∈ N} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hy hp
  rw [this, measure_empty]

/-- Almost sure statements about `Pcrit` hold for the state of an ordinary extraction. -/
theorem state_ae {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {p : ST2.State → Prop} (hp : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), p s) :
    ∀ᵐ ω ∂x.law, p (x.state ω) := by
  obtain ⟨-, -, -, hl, hh, hac, -⟩ := hx
  set N := toMeasurable (ST2.Pcrit : Measure ST2.State) {s | ¬ p s} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : (ST2.Pcrit : Measure ST2.State) N = 0 := (measure_toMeasurable _).trans hp
  have hr' : Measurable (fun z : S09.SphereMarked => ST2.resampledState z.1.1.1 z.1.2) :=
    P46.measurable_resampledState.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)
  have hA : MeasurableSet {q : S09.SphereMarked × ℝ | ST2.resampledState q.1.1.1.1 q.1.1.2 ∈ N} :=
    (hr'.comp measurable_fst) hN
  have h2 : ordinaryContinuumClass {q | ST2.resampledState q.1.1.1.1 q.1.1.2 ∈ N} = 0 := by
    refine Measure.quasiMeasurePreserving_fst.preimage_null
      (s := {z : S09.SphereMarked | ST2.resampledState z.1.1.1 z.1.2 ∈ N}) ?_
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (marked_state_null hN h0)
  have h3 := hac h2
  rw [Measure.map_apply (hl.prodMk hh) hA] at h3
  have h4 : ∀ᵐ ω ∂x.law, x.state ω ∉ N := measure_eq_zero_iff_ae_notMem.1 h3
  filter_upwards [h4] with ω hω
  by_contra hc
  exact hω (subset_toMeasurable _ _ hc)

/-- The metric clause of `S17.ExtractionInput`. -/
theorem length_metric (h9 : S01.P2_9) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) :
    ∀ᵐ ω ∂x.law, P02.IsLocalLengthMetric (x.metric ξ D ω) := by
  have hM := (P02.L2_10_of.2 ξ D hD).1
  have h := hM.local_length (ST2.Pcrit : Measure ST2.State) S01.sampledPlaneWindow
    (fun s => restrictField S01.sampledPlaneWindow (ST2.localField 2 s.1))
    (P46.sampledPlane_locallyAC P02.L2_10_of h9)
  filter_upwards [state_ae hx h] with ω hω
  have hpos : 0 < Real.exp ((ξ : ℝ) * x.height ω) := Real.exp_pos _
  have he : x.metric ξ D ω =
      P02.mulDistance (ENNReal.ofReal (Real.exp ((ξ : ℝ) * x.height ω))) ENNReal.ofReal_ne_top
        (S02.localMetric ξ D S01.sampledPlaneWindow
          (restrictField S01.sampledPlaneWindow (ST2.localField 2 (x.state ω).1))) := by
    ext q
    obtain ⟨a, b⟩ := q
    change S02.localMetric ξ D S01.sampledPlaneWindow (restrictField S01.sampledPlaneWindow (x.field ω)) (a, b) = _
    rw [OrdinaryData.field, P02.restrictField_shift_general le_top]
    exact hM.homogeneous _ _ _ a b
  rw [he]
  exact P02.isLocalLengthMetric_mulDistance _ hpos _ hω

#print axioms length_metric
end CriticalFK.P546
