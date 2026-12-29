import CriticalFK.P02WeightedGeometry
import CriticalFK.P02GermRestriction

/-! Weyl weighting commutes with internal restriction on arbitrary windows. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {V U : Window}

theorem restriction_germs (hVU : V ≤ U) (d : Distance U) (e : Distance V)
    (hd : IsLocalLengthMetric d)
    (hr : ∀ x y : V, internalDistance d {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = e (x, y)) (x : V) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      d (⟨y, hVU y.2⟩, ⟨z, hVU z.2⟩) = e (y, z) := by
  obtain ⟨N, hn, _, he⟩ := internalDistance_locally_eq d hd
    {z | z.1 ∈ (V : Set ℂ)} (V.isOpen.preimage continuous_subtype_val)
    ⟨x, hVU x.2⟩ x.2
  refine ⟨(P46.windowInclusion hVU) ⁻¹' N,
    (P46.windowInclusion hVU).continuous.continuousAt.preimage_mem_nhds hn, ?_⟩
  intro y hy z hz
  exact (he _ hy _ hz).symm.trans (hr y z)

theorem weightedLength_restrict (hVU : V ≤ U) (ξ : ℝ) (f : ℂ → ℝ)
    (d : Distance U) (e : Distance V) (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
    (hr : ∀ x y : V, internalDistance d {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = e (x, y)) (p : C(unitInterval, V)) :
    weightedLength ξ f d ((P46.windowInclusion hVU).comp p) = weightedLength ξ f e p := by
  simp only [weightedLength_eq_library, HigherDimLQGMetric.weightedLengthWith]
  apply HigherDimLQGMetric.partitionSup_congr
  intro a b _ _ _
  apply congrArg₂ (· * ·) rfl
  have hright : HigherDimLQGMetric.curveLengthWith (fun x y => e (x, y))
      (extendCurve p) a b = @LQGMetric.MetricGeometry.curveLength V
        (metricSpace e he).toPseudoEMetricSpace (extendCurve p) a b :=
    @HigherDimLQGMetric.curveLengthWith_edist V
      (metricSpace e he).toPseudoEMetricSpace (extendCurve p) a b
  rw [hright]
  change HigherDimLQGMetric.curveLengthWith
    (fun x y : U => d (x, y)) ((P46.windowInclusion hVU) ∘ extendCurve p) a b = _
  have hleft : HigherDimLQGMetric.curveLengthWith (fun x y => d (x, y))
      ((P46.windowInclusion hVU) ∘ extendCurve p) a b =
        @LQGMetric.MetricGeometry.curveLength U (metricSpace d hd).toPseudoEMetricSpace
          ((P46.windowInclusion hVU) ∘ extendCurve p) a b :=
    @HigherDimLQGMetric.curveLengthWith_edist U (metricSpace d hd).toPseudoEMetricSpace
      ((P46.windowInclusion hVU) ∘ extendCurve p) a b
  rw [hleft]
  apply @LQGMetric.MetricGeometry.curveLength_comp_eq_of_locally
    V (metricSpace e he).toPseudoEMetricSpace
    U (metricSpace d hd).toPseudoEMetricSpace (P46.windowInclusion hVU) (extendCurve p) a b
  intro t _
  obtain ⟨N, hN, hNdist⟩ := restriction_germs hVU d e hd hr (extendCurve p t)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_extendCurve p).continuousAt.preimage_mem_nhds hN)
  exact ⟨ε, hε, fun s _ s' _ hs hs' => hNdist _ (hball hs) _ (hball hs')⟩

theorem weightedCode_internal (hVU : V ≤ U) (ξ : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (d : Distance U) (e : Distance V) (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
    (hr : ∀ x y : V, internalDistance d {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = e (x, y)) (x y : V) :
    internalDistance (weightedCode ξ f hf d hd) {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = weylDistance ξ f e x y := by
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => ?_
    refine iInf_le_of_le ((P46.windowInclusion hVU).comp p) <|
      iInf_le_of_le (congrArg (P46.windowInclusion hVU) h0) <|
      iInf_le_of_le (congrArg (P46.windowInclusion hVU) h1) <|
      iInf_le_of_le (fun t => (p t).2) ?_
    rw [curveLength_weightedCode, weightedLength_restrict hVU ξ f d e hd he hr]
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_
    let q : C(unitInterval, V) :=
      ⟨fun t => ⟨p t, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
    have hq0 : q 0 = x := Subtype.ext (congrArg (fun z : U => z.1) h0)
    have hq1 : q 1 = y := Subtype.ext (congrArg (fun z : U => z.1) h1)
    have heq : (P46.windowInclusion hVU).comp q = p := by ext t; rfl
    rw [curveLength_weightedCode, ← heq, weightedLength_restrict hVU ξ f d e hd he hr]
    exact iInf_le_of_le q <| iInf_le_of_le hq0 <| iInf_le_of_le hq1 le_rfl

end CriticalFK.P02
