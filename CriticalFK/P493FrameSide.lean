import CriticalFK.S48StatementsFinite
import Mathlib.Topology.Homeomorph.Lemmas

/-! The side of a frame is fixed by its seam and its red point. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48
variable {D : S08.Filling}

theorem frame_perimeter_pos (F : Frame D) : 0 < D.1 := by
  obtain ⟨i, -, -⟩ := F.exact.2.2.2.2
  have := i.isLt
  omega

theorem frame_side_formula (F : Frame D) :
    F.place '' capSide F.cap =
      (connectedComponentIn (OnePoint.some '' Metric.sphere (0 : ℂ) 1)ᶜ
        (OnePoint.infty : ST3.Sphere))ᶜ := by
  have hr : redPoint F.cap ∉ ST1.interfaceTrace
      (ST1.representative F.cap.sample.1).1.val
      (ST1.representative F.cap.sample.1).2 (capLoop F.cap) := by
    intro hr
    have hm := F.seam ▸ mem_image_of_mem F.place hr
    rw [F.outer] at hm
    obtain ⟨z, -, hz⟩ := hm
    exact OnePoint.coe_ne_infty z hz
  unfold capSide
  rw [Set.image_compl_eq F.place.bijective,
    F.place.image_connectedComponentIn hr,
    Set.image_compl_eq F.place.bijective, F.seam, F.outer]

theorem frame_side (hCap : CapSphere) (F : Frame D) :
    F.place '' capSide F.cap = closedDisc := by
  obtain ⟨G, he, hG⟩ := (hCap D (frame_perimeter_pos F)).2 F.cap F.exact |>.2.2.2
  exact (frame_side_formula F).trans ((frame_side_formula G).symm.trans hG)

theorem frame_mem_side (hCap : CapSphere) (F : Frame D) (u : Cap F.cap) :
    F.place u ∈ closedDisc ↔ u ∈ capSide F.cap := by
  rw [← frame_side hCap F, F.place.injective.mem_set_image]

theorem frame_dart_side (hCap : CapSphere) (F : Frame D) (a : S03.DiskDart D.2) :
    F.place '' dartCell F.cap a ⊆ closedDisc := by
  rw [← frame_side hCap F]
  exact image_mono (((hCap D (frame_perimeter_pos F)).2 F.cap F.exact).2.1 a)

#print axioms frame_side
end CriticalFK.P493
