import CriticalFK.P192JordanBase

noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P192
open ST3 InteractingSLE.WangWu QuantumZipper.CA.Topo

theorem near_circle_inner {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ ε > 0, ∀ η : Loop, η.IsSimple → OnePoint.infty ∉ η.trace →
      dLoop (loopOf circleTour) η < ε → OnePoint.some w ∈ loopInterior η := by
  have hκ : 0 < (1 - ‖w‖) / 2 := by linarith
  have hu := (isCompact_range circleTour.continuous).uniformContinuousAt_of_continuousAt
    planeValue (fun z hz => planeValue_continuousAt (by
      obtain ⟨t, rfl⟩ := hz
      exact OnePoint.coe_ne_infty _)) (dist_mem_uniformity hκ)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  refine ⟨ε, hε, fun η hs hi hd => ?_⟩
  have hd' : P12.frechet circleTour (Quot.out η : ParametrizedLoop) < ε := by
    change rawLoopDist circleTour (Quot.out η) < ε
    rw [← dLoop_loopOf, show loopOf (Quot.out η) = η from Quot.out_eq η]
    exact hd
  obtain ⟨e, he⟩ := P12.frechet_exists_lt hd'
  let q : ParametrizedLoop := (Quot.out η).comp ⟨e, e.continuous⟩
  have hqr : range q = η.trace := by
    change range ((Quot.out η : ParametrizedLoop) ∘ e) = _
    rw [e.surjective.range_comp]
    rfl
  have hqi (t) : q t ≠ OnePoint.infty := fun h => hi (hqr ▸ ⟨t, h⟩)
  let L : C(unitInterval, ℂ) := ⟨planeValue ∘ q ∘ circleClock,
    (planeValue_comp_continuous q.continuous hqi).comp circleClock_continuous⟩
  have hclose (t : unitInterval) : ‖L t - circleLoop 1 t‖ < (1 - ‖w‖) / 2 := by
    have hdq : dist (circleTour (circleClock t)) (q (circleClock t)) < ε :=
      (ContinuousMap.dist_apply_le_dist (f := circleTour) (g := q) (circleClock t)).trans_lt he
    have hu' := hεu hdq ⟨circleClock t, rfl⟩
    change dist (planeValue (circleTour (circleClock t))) (L t) < _ at hu'
    rw [circleTour_clock] at hu'
    change dist (circleLoop 1 t) (L t) < _ at hu'
    rwa [dist_eq_norm, norm_sub_rev] at hu'
  have hLr : range L = P39.planeTrace η := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      change OnePoint.some (planeValue (q (circleClock t))) ∈ η.trace
      rw [coe_planeValue (hqi _), ← hqr]
      exact ⟨_, rfl⟩
    · intro hz
      change OnePoint.some z ∈ η.trace at hz
      obtain ⟨t, ht⟩ := hqr.symm ▸ hz
      obtain ⟨s, rfl⟩ := circleClock_surjective t
      refine ⟨s, ?_⟩
      change planeValue (q (circleClock s)) = z
      rw [ht]
      rfl
  have hin := near_circle_inside L (congrArg (planeValue ∘ q) circleClock_closed) hw hclose
  rw [hLr] at hin
  rw [← P39.inside_eq_loopInterior hs hi]
  exact ⟨w, hin, rfl⟩

theorem simple_eq_of_trace {η ζ : Loop} (hη : η.IsSimple) (hζ : ζ.IsSimple)
    (ht : η.trace = ζ.trace) : η = ζ := by
  obtain ⟨f, rfl, hf⟩ := hη
  obtain ⟨g, rfl, hg⟩ := hζ
  rw [trace_loopOf, trace_loopOf] at ht
  exact loopOf_eq_of_range hf hg ht

theorem inner_stable {η : Loop} (hs : η.IsSimple) (hi : OnePoint.infty ∉ η.trace)
    {z : ST3.Sphere} (hz : z ∈ loopInterior η) :
    ∃ ε > 0, ∀ ζ : Loop, ζ.IsSimple → OnePoint.infty ∉ ζ.trace →
      dLoop η ζ < ε → z ∈ loopInterior ζ := by
  obtain ⟨G, hGt, hGi⟩ := exists_homeomorph_jordanIn (P39.planeTrace_jordan hs hi)
  have hz' := (P39.inside_eq_loopInterior hs hi).symm ▸ hz
  obtain ⟨v, hv, rfl⟩ := hz'
  obtain ⟨w, hw, rfl⟩ := hGi.symm ▸ hv
  have hw' : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  let E : ST3.Sphere ≃ₜ ST3.Sphere := G.onePointCongr
  have hE : E OnePoint.infty = OnePoint.infty := rfl
  have hEs : E.symm OnePoint.infty = OnePoint.infty := rfl
  have hGt' : E '' (loopOf circleTour).trace = η.trace := by
    rw [trace_loopOf, circleTour_range, image_image]
    change (OnePoint.some ∘ G) '' sphere (0 : ℂ) 1 = _
    change (fun x => OnePoint.some (G x)) '' sphere (0 : ℂ) 1 = _
    rw [← Set.image_image, hGt]
    ext x
    cases x using OnePoint.rec with
    | infty => simp [hi]
    | coe v => simp [P39.planeTrace, OnePoint.coe_injective.mem_set_image]
  have hη : (loopOf circleTour).map E = η :=
    simple_eq_of_trace (simple_map E ⟨circleTour, rfl, circleTour_injective⟩) hs
      ((trace_map E _).trans hGt')
  have hη' : η.map E.symm = loopOf circleTour := by
    rw [← hη]
    exact P12.Curve.map_inverse E _
  obtain ⟨ε, hε, he⟩ := near_circle_inner hw'
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (map_continuous E.symm).continuousAt ε hε
  refine ⟨δ, hδ, fun ζ hζ hiζ hclose => ?_⟩
  have hdi : dLoop (loopOf circleTour) (ζ.map E.symm) < ε := by
    rw [← hη']
    change dist (η.map E.symm) (ζ.map E.symm) < ε
    rw [dist_comm]
    exact hd (by rwa [dist_comm])
  have hfi : OnePoint.infty ∉ (ζ.map E.symm).trace := by
    rw [trace_map]
    rintro ⟨v, hv, heq⟩
    have : v = OnePoint.infty := E.symm.injective (heq.trans hEs.symm)
    exact hiζ (this ▸ hv)
  have hm := he (ζ.map E.symm) (simple_map E.symm hζ) hfi hdi
  rw [interior_map E.symm hEs hiζ] at hm
  obtain ⟨v, hv, heq⟩ := hm
  have heq' := congrArg E heq
  simp only [Homeomorph.apply_symm_apply] at heq'
  change v = OnePoint.some (G w) at heq'
  exact heq' ▸ hv

abbrev JordanLoop := {η : Loop // η.IsSimple ∧ OnePoint.infty ∉ η.trace}

theorem isOpen_jordan_inner :
    IsOpen {x : JordanLoop × ST3.Sphere | x.2 ∈ loopInterior x.1.val} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨η, z⟩ hz
  have hzt : z ∈ η.val.traceᶜ := fun h => hz (Or.inl h)
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
    ((P170.trace_isClosed η.val).isOpen_compl.mem_nhds hzt)
  obtain ⟨V, hVK, hVo, hzV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance z K hK
  have hm : Disjoint η.val.trace K := Set.disjoint_right.2 fun _ hx => hKs hx
  obtain ⟨ε, hε, he⟩ := inner_stable η.property.1 η.property.2 hz
  have hmiss := (P170.isOpen_miss hKc).preimage
    (continuous_subtype_val : Continuous (Subtype.val : JordanLoop → Loop))
  have hηm : η ∈ {ζ : JordanLoop | Disjoint ζ.val.trace K} := hm
  filter_upwards [prod_mem_nhds (inter_mem (Metric.ball_mem_nhds η hε)
      (hmiss.mem_nhds hηm)) (hVo.mem_nhds hzV)] with x hx
  have hzinner : z ∈ loopInterior x.1.val :=
    he x.1.val x.1.property.1 x.1.property.2 (by
      have h := mem_ball.1 hx.1.1
      rw [dist_comm] at h
      exact h)
  have hVsub : V ⊆ x.1.val.traceᶜ := fun y hy hyt =>
    Set.disjoint_left.1 hx.1.2 hyt (hVK hy)
  change x.2 ∉ x.1.val.trace ∪ connectedComponentIn x.1.val.traceᶜ OnePoint.infty
  rintro (ht | ho)
  · exact hVsub hx.2 ht
  · have hc := hVc.isPreconnected.subset_connectedComponentIn hx.2 hVsub hzV
    have heq := connectedComponentIn_eq ho
    exact hzinner (Or.inr (heq.symm ▸ hc))

theorem isOpen_jordan_side (side : Bool) :
    IsOpen {x : JordanLoop × ST3.Sphere | x.2 ∈ S08.sideDomain x.1.val side} := by
  cases side
  · exact isOpen_jordan_inner
  · exact P170.isOpen_outer.preimage (continuous_subtype_val.prodMap continuous_id)

end CriticalFK.P192
