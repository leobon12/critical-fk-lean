import CriticalFK.P227IntervalOf

/-! Almost every target outside the window has a readout which the sampled targets
already show (p. 106, "at almost every point"; one clause of `S11.AnchorsComplete`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P227
open S11

/-- A property along an injective chart of the closed disk passes to the image measure;
the property itself need not be measurable. -/
theorem ae_map_chart {ν : Measure ℂ} {f : ℂ → Sph} (hf : Continuous f)
    (hi : InjOn f (closure IGBlueprint.D)) (hc : ν (closure IGBlueprint.D)ᶜ = 0)
    {p : Sph → Prop} (h : ∀ᵐ z ∂ν, p (f z)) : ∀ᵐ y ∂ν.map f, p y := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let G : Set ℂ := closure IGBlueprint.D \ N
  have hG : MeasurableSet G := isClosed_closure.measurableSet.diff hNm
  have hfG : MeasurableSet (f '' G) :=
    hG.image_of_continuousOn_injOn hf.continuousOn (hi.mono sdiff_subset)
  refine measure_mono_null (t := (f '' G)ᶜ) (fun y hy hyG => ?_) ?_
  · obtain ⟨z, hz, rfl⟩ := hyG
    exact hy (by_contra fun hh => hz.2 (hN hh))
  · rw [Measure.map_apply hf.measurable hfG.compl]
    refine measure_mono_null (t := (closure IGBlueprint.D)ᶜ ∪ N) (fun z hz => ?_)
      (measure_union_null hc hN0)
    by_contra hh
    have hh' : z ∈ G := by
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hh
      exact ⟨hh.1, hh.2⟩
    exact hz (mem_image_of_mem _ hh')

theorem rim_in_disk {ν : Measure ℂ} (h : P228.CircleGood ν) : ν (closure IGBlueprint.D)ᶜ = 0 := by
  refine measure_mono_null (t := S04.boundaryCircleᶜ) (fun z hz hh => hz ?_) h.1
  rw [closure_D, mem_closedBall_zero_iff]; exact (show ‖z‖ = 1 from hh).le

/-- Almost every point of D sees points of D in each of its neighbourhoods, with mass. -/
theorem ae_mass (ν : Measure ℂ) (D : Set ℂ) : ∀ᵐ z ∂ν, z ∈ D →
    ∀ O ∈ TopologicalSpace.countableBasis ℂ, z ∈ O → ν (O ∩ D) ≠ 0 := by
  have h : ∀ O ∈ TopologicalSpace.countableBasis ℂ, ∀ᵐ z ∂ν, z ∈ D → z ∈ O → ν (O ∩ D) ≠ 0 := by
    intro O _
    by_cases h0 : ν (O ∩ D) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz h1 h2
      exact absurd ⟨h2, h1⟩ hz
    · exact ae_of_all _ fun _ _ _ => h0
  filter_upwards [(ae_ball_iff (TopologicalSpace.countable_countableBasis ℂ)).2 h] with z hz h1 O hO
  exact hz O hO h1

theorem seed_mass_ne {ν : Measure ℂ} [IsFiniteMeasure ν] (h : ν univ ≠ 0) {A : Set ℂ}
    (hA : ν A ≠ 0) : seedLaw (0 : ℂ) ν A ≠ 0 := by
  have h1 : 0 < ν univ := pos_iff_ne_zero.2 h
  have h2 : ν univ < ⊤ := measure_lt_top _ _
  simp only [seedLaw, h1, h2, and_self, ite_true, lengthSampling, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 h2.ne) hA

theorem callerChart_to {d : DepthReader} {w : ComparisonSample} {s n : ℕ}
    (hv : ValidQuantumChart d w.1 s n) {y : ℂ} (hE : Ends ((w.2 s n).1, y)) :
    callerChart w s n ((w.1.quantum s n).embed y) =
      (w.1.quantum s n).sphereMap ∘ discChord (w.2 s n).1 y := by
  unfold callerChart
  rw [inverse_embed hv.2.1 hE.2.1]
  exact congrArg _ (S10.chordChart_disc hE.1 hE.2.1)

/-- **The exterior readouts of the sampled targets are complete.** -/
theorem exterior_ae (h44 : S04.L4_4_limit) (h65 : S10.L6_5_crosscuts) {d : DepthReader}
    {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}
    (hP : ComparisonLaw d K U p q P) {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) (K' : Set Sph) (V : Window) :
    ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → ∀ (U' : Window) (anchors : List DirectedPortion),
      (∀ a ∈ anchors, markerPoint a ∈ callerRegion w s n) →
      ∀ᵐ y ∂((w.1.quantum s n).disk.2.2 : Measure ℂ).map (w.1.quantum s n).embed,
        y ∉ onSphere V →
          anchoredReadout K' V (callerRegion w s n) (callerChart w s n y) anchors
            (fanPortion d w s n y) ∈ (targetReadout d w s n K' V U' anchors).exteriorPortions := by
  let D : Set (QuantumChart × ℂ) := {x | x.1.embed x.2 ∉ onSphere V}
  have hD : MeasurableSet D := (measurable_chart_embed
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen).measurableSet).compl
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  filter_upwards [ae_base hQ hP.2.2.2.1, sampled_dense h44 hP hQ s n, ae_targets hQ s n hD,
    sampled_fan h44 h65 hP hQ s n, sampled_extra h44 (fresh_fan h65) hP hQ s n]
    with w h1 h2 h3 h4 h5 hp U' anchors hA
  obtain ⟨hc, hd⟩ := h2 hp
  have hv := h1.2.2 s n hp
  have hF := callerMap hv
  have H := h4 hp (hd.1.2.2 0).1
  set q := w.1.quantum s n with hq
  have hfin : IsFiniteMeasure (rim q) := by unfold rim; infer_instance
  have hpos : rim q univ ≠ 0 := fun h0 => (hc.2.2 univ isOpen_univ
    ⟨(w.2 s n).1, mem_univ _, H.1.1⟩).ne' h0
  refine ae_map_chart (ν := rim q) (continuous_chart_embed q) hv.2.1 (rim_in_disk hc) ?_
  filter_upwards [h5 hp, ae_mass (rim q) {z | (q, z) ∈ D}] with z hz hm hzV
  have hEz : Ends ((w.2 s n).1, z) := hz.1.ends 0
  have hreg := callerRegion_eq w s n
  have hnear := near_readout hF hz.disk K' V anchors
    (fun a ha => by rw [← hreg]; exact hA a ha) 0 hzV
  obtain ⟨O, hO, hzO, hOn⟩ :=
    (TopologicalSpace.isBasis_countableBasis ℂ).mem_nhds_iff.1 hnear
  obtain ⟨k, hkO, hkD⟩ := (h3 O hO).2 (seed_mass_ne hpos (hm hzV O hO hzO))
  have hr := hOn hkO (k + 1) rfl hkD
  refine ⟨k, hkD, ?_⟩
  have e1 : fanPortion d w s n (q.embed z) =
      (pathTo (w.2 s n) (field0 d w.1 s n) z).map q.sphereMap := branchForTarget_eq hv hEz
  have e2 := fanPortion_eq hv H.1.ends k
  have e3 := callerChart_to hv hEz
  have e4 := callerChart_eq hv H.1.ends k
  show anchoredReadout K' V (callerRegion w s n) (callerChart w s n (q.embed z)) anchors
      (fanPortion d w s n (q.embed z)) =
    anchoredReadout K' V (callerRegion w s n) (callerChart w s n (targetPoint w s n k)) anchors
      (fanPortion d w s n (targetPoint w s n k))
  rw [e1, e2, e3, e4, hreg]
  exact hr

end CriticalFK.P227
#print axioms CriticalFK.P227.exterior_ae
