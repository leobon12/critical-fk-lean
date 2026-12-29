import CriticalFK.P1637Frames
import CriticalFK.P783Sides
import CriticalFK.P782Measurable
import CriticalFK.P49ResamplingAlgebra
import CriticalFK.P591Reading

/-! P1637: what the two charts show of a sphere which was first seen in the frame u and then got the marks p. In both charts it is ONE
function `seen` of the unmarked sphere and the frame, now with the colour of the point 0 and the places of the cells. So the hypotheses
of `evenFace_of_frames` hold at every good sample; the proof of the old clause `face` serves for the new one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open I01 ST3 S08

abbrev Triple := Fin 3 → ST2.Sphere

/-- The side of the marked loop which becomes the side of ∞. -/
def redOf (x : DecoratedPalmPoint) : Set ST3.Sphere := sideDomain x.2.2.1 (!x.2.2.2)

/-- Places of closed sets after the change to the frame p. -/
def placesIn (K : S12.Address → Set ST1.Sphere) (p : Triple) : Placements := fun A i =>
  decide ((ST2.normalizingMap p).symm '' K A ∩ ballUnion i).Nonempty

/-- The sphere x with height h and cells K, seen in the frame p. -/
def seen (x : DecoratedPalmPoint) (h : ℝ) (K : S12.Address → Set ST1.Sphere) (p : Triple) : MarkedTarget × Placements :=
  ((((P623.movedPalm x p).1,(P623.movedPalm x p).2.1),
    ((P623.movedPalm x p).2.2.1,decide (p 0 ∈ sideDomain x.2.2.1 x.2.2.2)),h),placesIn K p)

/-- The embedded sphere in the frame u with the marks m. -/
def framed (x : DecoratedPalmPoint) (h : ℝ) (K : S12.Address → Set ST1.Sphere) (u m : Triple) : EmbeddedPart :=
  (((((((P623.movedPalm x u).1,(P623.movedPalm x u).2.1),m) : S09.SphereSample),((P623.movedPalm x u).2.2.1,false)),h),placesIn K u)

/-- The marks p, read in the frame u. -/
def readIn (u p : Triple) : Triple := fun i => (ST2.normalizingMap u).symm (p i)

/-- The code of a closed set gives the set back. -/
theorem code_closed {C : Set ST1.Sphere} (hC : IsClosed C) :
    {z | ∀ i, z ∈ ballUnion i → decide (C ∩ ballUnion i).Nonempty = true} = C := by
  ext z
  refine ⟨fun h => ?_, fun h i hi => decide_eq_true ⟨z,h,hi⟩⟩
  by_contra hz
  obtain ⟨i,h1,h2⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) hC.isOpen_compl (singleton_subset_iff.2 hz)
  obtain ⟨w,hw,hw'⟩ := of_decide_eq_true (h i (h1 rfl))
  exact h2 hw' hw

section one
variable {x : DecoratedPalmPoint} (hs : x.2.2.1.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ x.2.2.1.trace) (h : ℝ) {K : S12.Address → Set ST1.Sphere} (hK : ∀ A, IsClosed (K A))
  {u : Triple} (hu : ST2.DistinctMarks u) (hr : u 2 ∈ redOf x)
include hs hi hu hr

theorem sides_in : sideDomain (P623.movedPalm x u).2.2.1 true = (ST2.normalizingMap u).symm '' redOf x ∧
    sideDomain (P623.movedPalm x u).2.2.1 false = (ST2.normalizingMap u).symm '' sideDomain x.2.2.1 x.2.2.2 := by
  have h2 : ST2.normalizingMap u OnePoint.infty = u 2 := (ST2.normalizingMap_spec hu).2 2
  have h3 := P783.moved_sides hs hi (ST2.normalizingMap u).symm (b := !x.2.2.2) (by
    change ST2.normalizingMap u OnePoint.infty ∈ _
    rw [h2]; exact hr)
  rw [Bool.not_not] at h3
  exact h3

theorem mark_red (p : Triple) : framed x h K u (readIn u p) ∈ thirdRed ↔ p 2 ∈ redOf x := by
  change (ST2.normalizingMap u).symm (p 2) ∈ sideDomain (P623.movedPalm x u).2.2.1 true ↔ _
  rw [(sides_in hs hi hu hr).1, (ST2.normalizingMap u).symm.injective.mem_set_image]

theorem mass_red : redMass (seen x h K u).1 = (x.1.2 : Measure ST3.Sphere) (redOf x) := by
  change ((P623.movedPalm x u).1.2 : Measure ST3.Sphere) (sideDomain (P623.movedPalm x u).2.2.1 true) = _
  rw [(sides_in hs hi hu hr).1]
  change ((ST2.resampledState x.1 u).2 : Measure ST3.Sphere) _ = _
  rw [P49.resampledState_area]
  refine ((ST2.normalizingMap u).symm.toMeasurableEquiv.map_apply _).trans ?_
  congr 1
  exact preimage_image_eq _ (ST2.normalizingMap u).symm.injective

include hK

theorem cells_in (m : Triple) (A : S12.Address) :
    cellSet ((fun _ => .inl ()),framed x h K u m) A = (ST2.normalizingMap u).symm '' K A :=
  code_closed ((ST2.normalizingMap u).symm.isClosedMap _ (hK A))

/-- The chart `sphere` shows the sphere in the frame u. -/
theorem seen_sphere (m : Triple) : faceOf .sphere (framed x h K u m) = seen x h K u := by
  have e : ¬ (ReadChart.sphere = ReadChart.marks) := by decide
  have h0 : (ST2.normalizingMap u).symm (u 0) = ST2.standardMarks 0 := by
    rw [Homeomorph.symm_apply_eq]; exact ((ST2.normalizingMap_spec hu).2 0).symm
  refine Prod.ext (Prod.ext ?_ (Prod.ext (Prod.ext ?_ (decide_eq_decide.2 ?_)) rfl)) (funext fun A => funext fun i => decide_eq_decide.2 ?_)
  · change gaugeTarget .sphere _ = _
    simp only [gaugeTarget, ite_eq_right e]; rfl
  · change Loop.map (gaugeMap .sphere _) _ = _
    simp only [gaugeMap, ite_eq_right e]; exact P38.loop_map_refl _
  · change (if ReadChart.sphere = ReadChart.marks then _ else ST2.standardMarks 0) ∈ sideDomain (P623.movedPalm x u).2.2.1 false ↔ _
    rw [ite_eq_right e, (sides_in hs hi hu hr).2, ← h0, (ST2.normalizingMap u).symm.injective.mem_set_image]
  · rw [cells_in hs hi h hK hu hr]
    simp only [gaugeMap, ite_eq_right e, Homeomorph.refl_apply, id_eq, image_id']

/-- The chart `marks` shows the sphere in the frame p. -/
theorem seen_marks {p : Triple} (hp : ST2.DistinctMarks p) :
    faceOf .marks (framed x h K u (readIn u p)) = seen x h K p := by
  have ht := congrArg Homeomorph.symm (P49.normalizingMap_trans hu hp)
  have e1 : ∀ z, (ST2.normalizingMap (readIn u p)).symm ((ST2.normalizingMap u).symm z) = (ST2.normalizingMap p).symm z := fun z =>
    congrArg (fun f : ST2.Sphere ≃ₜ ST2.Sphere => f z) ht
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ (decide_eq_decide.2 ?_)) rfl))
    (funext fun A => funext fun i => decide_eq_decide.2 ?_)
  · exact P49.resampledState_comp x.1 hu hp
  · change mapCollection _ (mapCollection _ _) = mapCollection _ _
    rw [← P38.mapCollection_trans, ← ht]; rfl
  · change Loop.map _ (Loop.map _ _) = Loop.map _ _
    rw [← P38.loop_map_trans, ← ht]; rfl
  · change (ST2.normalizingMap u).symm (p 0) ∈ sideDomain (P623.movedPalm x u).2.2.1 false ↔ _
    rw [(sides_in hs hi hu hr).2, (ST2.normalizingMap u).symm.injective.mem_set_image]
  · rw [cells_in hs hi h hK hu hr]
    have e2 : gaugeMap .marks (framed x h K u (readIn u p)).1.1.1 '' ((ST2.normalizingMap u).symm '' K A) =
        (ST2.normalizingMap p).symm '' K A := by
      rw [image_image]; exact image_congr fun z _ => e1 z
    rw [e2]

end one

end CriticalFK.P1637
#print axioms CriticalFK.P1637.seen_sphere
#print axioms CriticalFK.P1637.seen_marks
#print axioms CriticalFK.P1637.mass_red
