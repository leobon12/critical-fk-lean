import CriticalFK.P191Sizes
import CriticalFK.P192Literature
import CriticalFK.P70InterfaceCircle

/-! Placements with simple tours for every finite sample, from the uniformization of the finite flag
surface (`P192.FinitePlacement`, worked on under P192): the interfaces are circles (P70). -/
noncomputable section
open Set
namespace CriticalFK.P191
open S09

theorem everySamplePlaced_of (h : P192.FinitePlacement) : EverySamplePlaced := by
  intro x
  obtain ⟨H, hH⟩ := h x
  refine ⟨H, fun i => ⟨fun t => H (P70.interfaceCircle (ST1.representative x.2.1) i t).val,
    H.continuous.comp (continuous_subtype_val.comp (Homeomorph.continuous _))⟩, hH, fun i => ⟨?_, ?_⟩⟩
  · exact H.injective.comp (Subtype.val_injective.comp (Homeomorph.injective _))
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, Subtype.property _, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht⟩ := (P70.interfaceCircle (ST1.representative x.2.1) i).surjective ⟨u, hu⟩
      exact ⟨t, congrArg (fun v => H v.val) ht⟩

/-- The marked comparison from the coupling of one size at a time and uniformization. -/
theorem comparison_of_sizeCoupling (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.E3_1b)
    (h3 : CriticalFK.S08.P5_9) (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S08.U5_9_measurable) (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : P192.FinitePlacement) (h8 : SizeCoupling) : CriticalFK.S09.FixedSizeMarkedComparison :=
  comparison_of_sizes h1 h2 h3 h4 h5 h6 (everySamplePlaced_of h7) h8

#print axioms comparison_of_sizeCoupling
end CriticalFK.P191
