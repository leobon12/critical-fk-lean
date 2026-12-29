import CriticalFK.P973Outline

/-! Successful raw children satisfy the component geometry used in the outline. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P973
open S05 S07

theorem raw_child_geometry {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P100.Fair g) {n : ℕ} {a : PinchDisk S05.D}
    (ha : rawCut 2 d g n = some a) : RawChildGeometry d g a := by
  obtain ⟨hc, -, rfl⟩ := P100.raw_iff.1 ha
  have himage : (P100.recd 2 d g (rationalPoint n)).chart '' IGBlueprint.D =
      bornRegion d g (rationalPoint n) := (hc.chart hd hg).bij.image_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [himage]
    exact P149.bornRegion_component hc.2.2.1
  · intro s hs
    rw [himage]
    exact P149.bornRegion_before hc.2.2.1 hs
  · rw [himage]
    exact P149.bornRegion_off_target hc.2.2.1 hc.2.2.2
  · rw [himage]
    intro hcollar
    exact hc.2.2.2 (P103.target_unique
      ⟨P149.bornRegion_component hc.2.2.1, hcollar⟩ (P112.target_spec hd hg.1 _))

/-- Every child shared across a fork is born strictly before the reference fork. -/
theorem Gap2_of : CriticalFK.P930.Gap2 :=
  Gap2_outline fun _ _ hd hg _ _ ha => raw_child_geometry hd hg ha

end CriticalFK.P973
