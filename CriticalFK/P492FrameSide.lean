import CriticalFK.P492ChildFrames
import Mathlib.Topology.Homeomorph.Lemmas

/-! The disk side is independent of the choice of frame. -/
noncomputable section
open Set
namespace CriticalFK.P492
open S48

theorem frame_side_image (hcap : S48.CapSphere) {D : S08.Filling} (F : Frame D) :
    F.place '' capSide F.cap = closedDisc := by
  obtain ⟨G, hG, hg⟩ := ((hcap D (frame_perimeter_pos F)).2 F.cap F.exact).2.2.2
  have hh (H : Frame D) : H.place '' capSide H.cap =
      (connectedComponentIn (OnePoint.some '' Metric.sphere (0 : ℂ) 1)ᶜ
        (OnePoint.infty : ST3.Sphere))ᶜ := by
    have hr : redPoint H.cap ∈ (ST1.interfaceTrace (ST1.representative H.cap.sample.1).1.val
        (ST1.representative H.cap.sample.1).2 (capLoop H.cap))ᶜ := by
      intro hr
      have hi := mem_image_of_mem H.place hr
      rw [H.seam, H.outer] at hi
      rcases hi with ⟨z, hz, he⟩
      exact OnePoint.coe_ne_infty z he
    rw [capSide, image_compl_eq H.place.bijective, H.place.image_connectedComponentIn hr,
      image_compl_eq H.place.bijective, H.seam, H.outer]
  exact (hh F).trans ((hh G).symm.trans hg)

theorem frame_side (hcap : S48.CapSphere) {D : S08.Filling} (F : Frame D) (z : Cap F.cap) :
    F.place z ∈ closedDisc ↔ z ∈ capSide F.cap := by
  rw [← frame_side_image hcap F, F.place.injective.mem_set_image]

theorem frame_dart_closed (hcap : S48.CapSphere) {D : S08.Filling} (F : Frame D)
    (a : S03.DiskDart D.2) : F.place '' dartCell F.cap a ⊆ closedDisc := by
  rintro z ⟨u, hu, rfl⟩
  exact (frame_side hcap F u).2 (((hcap D (frame_perimeter_pos F)).2 F.cap F.exact).2.1 a hu)

#print axioms frame_dart_closed
end CriticalFK.P492
