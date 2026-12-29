import CriticalFK.P1408Outline
import CriticalFK.P1408Geometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1408

open LQGMetric.MetricGeometry

/-- Local equality of internal and ambient distances gives the continuity of
the internal-space inclusion even when the ambient window is disconnected. -/
theorem continuous_internal_mk {O : Window} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) {W : Set O} (hW : IsOpen W) :
    letI : PseudoEMetricSpace O := (P02.metricSpace d hd).toPseudoEMetricSpace
    Continuous (InternalSpace.mk : W → InternalSpace W) := by
  letI : PseudoEMetricSpace O := (P02.metricSpace d hd).toPseudoEMetricSpace
  apply continuous_iff_continuousAt.2
  intro x
  change Tendsto _ (𝓝 x) (𝓝 _)
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN, -, he⟩ := P02.internalDistance_locally_eq d hd W hW x.val x.property
  have hxN := mem_of_mem_nhds hN
  have hn : ∀ᶠ z : W in 𝓝 x, z.val ∈ N :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hN
  have hc : Tendsto (fun z : W => d (z.val, x.val)) (𝓝 x) (𝓝 0) := by
    have hc' : Continuous (fun z : W => d (z.val, x.val)) :=
      d.continuous.comp (continuous_subtype_val.prodMk continuous_const)
    simpa only [hd.metric.1] using hc'.tendsto x
  filter_upwards [hn, hc.eventually_lt_const hε] with z hz hdist
  change internalEDist W z.val x.val < ε
  rw [← P02.internalDistance_eq_library d hd, he _ hz _ hxN]
  exact hdist

theorem continuous_internal {O : Window} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) {W : Set O} (hW : IsOpen W) :
    Continuous (fun p : W × W => P02.internalDistance d W p.1.val p.2.val) := by
  letI : PseudoEMetricSpace O := (P02.metricSpace d hd).toPseudoEMetricSpace
  have h := continuous_edist.comp ((continuous_internal_mk hd hW).prodMap
    (continuous_internal_mk hd hW))
  simpa only [Function.comp_def, Prod.map, InternalSpace.edist_def, InternalSpace.val_mk,
    P02.internalDistance_eq_library d hd] using h

theorem continuous_exit {O : Window} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) {W : Set O} (hW : IsOpen W) (K : Set O) :
    Continuous (fun p : W => ⨅ q ∈ W \ K, P02.internalDistance d W p.val q) := by
  letI : PseudoEMetricSpace O := (P02.metricSpace d hd).toPseudoEMetricSpace
  let S : Set (InternalSpace W) := {q | q.val ∉ K}
  have h := (Metric.continuous_infEDist (s := S)).comp (continuous_internal_mk hd hW)
  have he (p : W) : Metric.infEDist (InternalSpace.mk p) S =
      ⨅ q ∈ W \ K, P02.internalDistance d W p.val q := by
    change (⨅ q : W, ⨅ (_ : q.val ∉ K), internalEDist W p.val q.val) = _
    simp only [iInf_subtype, Set.mem_sdiff, iInf_and,
      P02.internalDistance_eq_library d hd]
  simpa only [Function.comp_def, he] using h

/-- Continuity on the component squares is continuity at every pair in the
same component of an open domain. -/
theorem endpoint_continuousAt {Ω : Type} {O : Window} {W : ℕ → Type}
    {E : S17.PassageData Ω O W} {ω : Ω} (hc : EndpointRegular E ω)
    {U : Set O} (hU : IsOpen U) {x y : O} (hxy : S17.SameComponent U x y) :
    ContinuousAt (fun p : O × O => S17.F_U E ω U p.1 p.2) (x,y) := by
  haveI : LocallyConnectedSpace O := O.isOpen.locallyConnectedSpace
  apply (hc U hU x hxy.1).continuousAt
  exact (hU.connectedComponentIn.prod hU.connectedComponentIn).mem_nhds
    ⟨mem_connectedComponentIn hxy.1, hxy.2⟩

end CriticalFK.P1408
