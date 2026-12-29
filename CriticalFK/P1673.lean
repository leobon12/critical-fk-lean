import CriticalFK.P1673Loop
import CriticalFK.P539Positive

/-! P1673: `P1641.Gap7`: the marked loop of the rebuilt extraction, with its sides, filling areas and length. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1673
open I01 P557 P1641

/-- All four limits at a record, with a Borel reader L of the length. -/
def Clause (L : ST2.State × ST3.Loop → ℝ) (e : Rec) : Prop :=
  Tendsto (fun j => ST3.dLoop (ST3.loopOf (tour (e.1 j))) e.2.1.2.1.1.2.1) atTop (𝓝 0) ∧
  (∀ side : Bool, Tendsto (fun j => sideMass side (e.1 j)) atTop
    (𝓝 (S08.sideArea (e.2.1.2.1.1.1.1.1,e.2.1.2.1.1.2.1,side)))) ∧
  (∀ flip : Bool, Tendsto (fun j => S09.markedFillingArea (marked (e.1 j).1) (if flip then !false else false)) atTop
    (𝓝 (S08.sideArea (e.2.1.2.1.1.1.1.1,e.2.1.2.1.1.2.1,if flip then !e.2.1.2.1.1.2.2 else e.2.1.2.1.1.2.2)))) ∧
  Tendsto (fun j => (S09.markedDegree (marked (e.1 j).1) : ℝ) / S03.B (marked (e.1 j).1).1.1) atTop
    (𝓝 (L (e.2.1.2.1.1.1.1.1,e.2.1.2.1.1.2.1)))

theorem sphere_measurable : Measurable fun e : Rec => e.2.1.2.1.1 := measurable_snd.fst.snd.fst.fst

theorem clause_measurable {L : ST2.State × ST3.Loop → ℝ} (hL : Measurable L) : Measurable (Clause L) := by
  have := P12.loop_secondCountable
  have hs : Measurable fun y : S09.SphereMarked => y.1.1.1 := measurable_fst.fst.fst
  have hl : Measurable fun y : S09.SphereMarked => y.2.1 := measurable_snd.fst
  have hb : Measurable fun y : S09.SphereMarked => y.2.2 := measurable_snd.snd
  refine Measurable.and ?_ (Measurable.and (Measurable.forall fun side => ?_)
    (Measurable.and (Measurable.forall fun flip => ?_) ?_))
  · refine tendsto_measurable (g := fun _ => 0) (fun j => ?_) measurable_const
    exact (loop_measurable.comp (stage_measurable j)).dist (hl.comp sphere_measurable)
  · exact tendsto_measurable (fun j => (sideMass_measurable side).comp (stage_measurable j))
      (P170.measurable_sideArea.comp ((hs.prodMk (hl.prodMk measurable_const)).comp sphere_measurable))
  · exact tendsto_measurable (fun j => (filling_measurable _).comp (finite_measurable j))
      (P170.measurable_sideArea.comp ((hs.prodMk (hl.prodMk
        ((measurable_of_countable fun b : Bool => if flip then !b else b).comp hb))).comp sphere_measurable))
  · exact tendsto_measurable (fun j => degree_measurable.comp (finite_measurable j))
      (hL.comp ((hs.prodMk hl).comp sphere_measurable))

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- What holds for almost every marked sphere holds for the limit spheres of an extraction. -/
theorem ae_sphere (hx : IsRawChartExtraction x) {p : S09.SphereMarked → Prop} (h : ∀ᵐ y ∂S09.sphereMarkedLaw, p y) :
    ∀ᵐ ω ∂x.primary.law, p (x.sphere ω) := by
  have h1 : ∀ᵐ q ∂pairContinuumClass, p q.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae h)
  exact ae_of_ae_map (hx.1.2.1.prodMk hx.1.2.2.1).aemeasurable (hx.1.2.2.2.1.ae_le h1)

theorem ae_sphere_copy (hx : IsRawChartExtraction x) {p : S09.SphereMarked → Prop} (h : ∀ᵐ y ∂S09.sphereMarkedLaw, p y) :
    ∀ᵐ e ∂lawOf x, p e.2.1.2.1.1 := by
  refine ae_of_ae_map sphere_measurable.aemeasurable ?_
  rw [map_law hx sphere_measurable.aemeasurable]
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ ω ∂x.primary.law, x.sphere ω ∉ N := ae_sphere hx (measure_eq_zero_iff_ae_notMem.1 hN0)
  exact ((ae_map_iff hx.1.2.1.aemeasurable hNm.compl).2 h1).mono fun y hy => by_contra fun hc => hy (hN hc)

/-- The clause at the record of a good sample. -/
theorem clause_record {L : ST2.State × ST3.Loop → ℝ} {ω : Ω} (h : x.SpatialComparison ω) (hr : P191.RegularLoop (x.sphere ω))
    (hL : S09.intrinsicLength (x.sphere ω).1.1.1 (x.sphere ω).2.1 = L ((x.sphere ω).1.1.1,(x.sphere ω).2.1)) :
    Clause L (record x ω) := by
  obtain ⟨-,-,hw,-,-,⟨η,h1,h2⟩,hM,-⟩ := h
  obtain ⟨-,-,-,-,-,-,-,-,-,-,hF,hD⟩ := hM
  have hp (j : ℕ) : S09.placedArea (x.finiteMarked j ω).1 (place (stageOf x j ω)) =
      S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j) := by rw [place_stageOf]
  have he (j : ℕ) : ST3.loopOf (tour (stageOf x j ω)) = ST3.loopOf (η j) := by
    refine P192.loopOf_eq_of_range (tour_injective _) (h1 j).1 ?_
    rw [tour_range, place_stageOf, (h1 j).2]
    rfl
  have h3 : Tendsto (fun j => ST3.dLoop (ST3.loopOf (tour (stageOf x j ω))) (x.sphere ω).2.1) atTop (𝓝 0) := by
    simpa only [he] using h2
  have : IsProbabilityMeasure ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) := inferInstance
  have (j : ℕ) : IsProbabilityMeasure (S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j)) :=
    P192.placedArea_prob _ _
  refine ⟨h3,fun side => ?_,hF,?_⟩
  · have h4 := P191.side_areas hw (fun j => ⟨tour (stageOf x j ω),rfl,tour_injective _⟩) hr.1 hr.2.1 hr.2.2
      (tendsto_iff_dist_tendsto_zero.2 h3) side
    refine h4.congr fun j => ?_
    rw [← hp]
    exact (sideMass_eq side (stageOf x j ω)).symm
  · rw [hL] at hD
    exact hD
end

/-- **`P1641.Gap7`.** Used: the cut identity of P5.9 (Borel reader of the length, two sides) and that almost all loops of
the sphere are simple. -/
theorem Gap7_of (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.P1641.Gap7 := by
  intro Ω _ x hx
  obtain ⟨⟨L,hL,-,hl⟩,-⟩ := P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed
  have hr : ∀ᵐ y ∂S09.sphereMarkedLaw, P191.RegularLoop y := by
    filter_upwards [P191.regular_ae h9 hC, P192.marked_is_loop] with y h ⟨i,hi⟩ using h i hi
  have key : ∀ᵐ e ∂lawOf x, Clause L e := by
    refine ae_rebuilt' hx (clause_measurable hL) ?_
    filter_upwards [hx.1.2.2.2.2.2, ae_sphere hx hr, ae_sphere hx hl] with ω a b c using clause_record a b c
  filter_upwards [key, ae_sphere_copy hx hl] with e ⟨h1,h2,h3,h4⟩ h5
  refine ⟨⟨fun j => tour (e.1 j),fun j => ⟨tour_injective _,tour_range _⟩,h1,fun side => ?_⟩,h3,?_⟩
  · exact (h2 side).congr fun j => sideMass_eq side (e.1 j)
  · change Tendsto _ atTop (𝓝 (S09.intrinsicLength e.2.1.2.1.1.1.1.1 e.2.1.2.1.1.2.1))
    rw [h5]
    exact h4

#print axioms Gap7_of
end CriticalFK.P1673
