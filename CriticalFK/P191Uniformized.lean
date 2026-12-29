import CriticalFK.P191SideCoupling
import CriticalFK.ST4Finite

/-! Every finite sample has a placement: this follows from `ST4.FiniteSetup` (page 3, owner P266), whose
second part is the unique normalized uniformization of every finite map. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.P191

theorem FinitePlacement_of (h : CriticalFK.ST4.FiniteSetup) : P192.FinitePlacement := by
  intro x
  have hp := markMeasure_probability (ST1.representative x.2.1).1.val
  obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure (ST1.markMeasure (ST1.representative x.2.1).1.val)
  obtain ⟨f, ⟨hf, -⟩, -⟩ := h.2.1.1 x.1 (ST1.representative x.2.1).1 t
  obtain ⟨⟨H, hH⟩, -⟩ := id hf
  exact ⟨H, H, hH ▸ hf, ContinuousMap.Homotopic.refl _⟩

/-- The marked comparison from named statements and the coupling side by side. -/
theorem comparison_of_sides (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.E3_1b)
    (h3 : CriticalFK.S08.P5_9) (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S08.U5_9_measurable) (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.ST4.FiniteSetup) (h8 : SideCoupling) : CriticalFK.S09.FixedSizeMarkedComparison :=
  comparison_of_sideCoupling h1 h2 h3 h4 h5 h6 (FinitePlacement_of h7) h8

#print axioms comparison_of_sides
end CriticalFK.P191
