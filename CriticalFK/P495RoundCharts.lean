import CriticalFK.P495DensePlacements

/-! P495: charts on the fixed closed source sides of round placements. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

def sourceClosedSide (x : FiniteMarked) (side : Bool) : Set (Source x.1) :=
  if side then (S03.blueSide (ST1.representative x.1.2.1) x.2.1)ᶜ else
    S03.blueSide (ST1.representative x.1.2.1) x.2.1 ∪ P191.sourceTrace x.1 x.2.1

theorem RoundPlacement.closed_iff {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (z : Source x.1) :
    p.place z ∈ closedDisc ↔ z ∈ sourceClosedSide x side := by
  have hb := p.place.injective.mem_set_image (s := S03.blueSide (ST1.representative x.1.2.1) x.2.1) (a := z)
  have hr := p.place.injective.mem_set_image (s := P191.sourceTrace x.1 x.2.1) (a := z)
  rw [p.blue] at hb
  rw [p.rim] at hr
  cases side
  · rw [closedDisc_union]
    change (_ ∨ _) ↔ (_ ∨ _)
    exact or_congr hb hr
  · change (p.place z ∈ closedDisc ↔ z ∉ S03.blueSide (ST1.representative x.1.2.1) x.2.1)
    simp only [↓reduceIte, mem_compl_iff] at hb
    tauto

theorem RoundPlacement.sourceSide_closed {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) : IsClosed (sourceClosedSide x side) := by
  have he : sourceClosedSide x side = p.place ⁻¹' closedDisc := by
    ext z
    exact (p.closed_iff z).symm
  rw [he]
  exact closedDisc_closed.preimage p.place.continuous

def closedDiskSphere : S07.ClosedDisk ≃ₜ (closedDisc : Set Sphere) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (Metric.closedBall (0 : ℂ) 1)

theorem closedDiskSphere_apply (z : S07.ClosedDisk) :
    (closedDiskSphere z).val = OnePoint.some z.val := rfl

theorem closedDiskSphere_symm_apply (z : (closedDisc : Set Sphere)) :
    OnePoint.some (closedDiskSphere.symm z).val = z.val := by
  exact congrArg Subtype.val (closedDiskSphere.apply_symm_apply z)

def RoundPlacement.disk {x : FiniteMarked} {side : Bool} (p : RoundPlacement x side) :
    C(sourceClosedSide x side, S07.ClosedDisk) :=
  ⟨fun z => closedDiskSphere.symm ⟨p.place z.val, (p.closed_iff z.val).2 z.property⟩,
    closedDiskSphere.symm.continuous.comp
      ((p.place.continuous.comp continuous_subtype_val).subtype_mk _)⟩

theorem RoundPlacement.disk_spec {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (z : sourceClosedSide x side) :
    OnePoint.some (p.disk z).val = p.place z.val :=
  closedDiskSphere_symm_apply _

def RoundPlacement.chart {x : FiniteMarked} {side : Bool} (p : RoundPlacement x side)
    (e : SphereClosureMap) : C(sourceClosedSide x side, Sphere) := e.comp p.disk

theorem RoundPlacement.chart_eq {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) {H : Sphere ≃ₜ Sphere} {e : SphereClosureMap}
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension e z)
    (z : sourceClosedSide x side) : p.chart e z = H (p.place z.val) := by
  rw [← p.disk_spec z, he _ (p.disk z).property]
  simp only [closureExtension, (p.disk z).property, ↓reduceDIte]
  rfl

theorem RoundPlacement.chart_joint_continuous {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) :
    Continuous (fun q : SphereClosureMap × sourceClosedSide x side => p.chart q.1 q.2) :=
  continuous_eval.comp (continuous_fst.prodMk (p.disk.continuous.comp continuous_snd))

def RoundPlacement.tourDisk {x : FiniteMarked} {side : Bool} (p : RoundPlacement x side)
    (i : SourceLoop x.1) (hi : P191.sourceTrace x.1 i ⊆ sourceClosedSide x side) :
    C(LoopCircle, S07.ClosedDisk) :=
  ⟨fun t => closedDiskSphere.symm ⟨p.tour i t, by
      obtain ⟨z, hz, he⟩ := (p.placed.2 i).2 ▸ mem_range_self t
      rw [← he]
      exact (p.closed_iff z).2 (hi hz)⟩,
    closedDiskSphere.symm.continuous.comp ((p.tour i).continuous.subtype_mk _)⟩

def RoundPlacement.chartTour {x : FiniteMarked} {side : Bool} (p : RoundPlacement x side)
    (i : SourceLoop x.1) (hi : P191.sourceTrace x.1 i ⊆ sourceClosedSide x side)
    (e : SphereClosureMap) : ParametrizedLoop := e.comp (p.tourDisk i hi)

theorem RoundPlacement.chartTour_eq {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (i : SourceLoop x.1)
    (hi : P191.sourceTrace x.1 i ⊆ sourceClosedSide x side)
    {H : Sphere ≃ₜ Sphere} {e : SphereClosureMap}
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension e z) :
    p.chartTour i hi e = postTour H p.tour i := by
  ext t
  have hs : OnePoint.some (p.tourDisk i hi t).val = p.tour i t :=
    closedDiskSphere_symm_apply _
  change e (p.tourDisk i hi t) = H (p.tour i t)
  rw [← hs, he _ (p.tourDisk i hi t).property]
  simp only [closureExtension, (p.tourDisk i hi t).property, ↓reduceDIte]

#print axioms RoundPlacement.closed_iff
#print axioms RoundPlacement.chart_eq
#print axioms RoundPlacement.chartTour_eq
end CriticalFK.P495
