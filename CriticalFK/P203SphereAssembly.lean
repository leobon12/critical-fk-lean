import CriticalFK.P203Kernels
import CriticalFK.S10StatementsReconstruction

/-! The sphere assembly uses no arc-content or loop-intensity literature
obligation. The selector enters only through its coupling specification. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P203
open S10

/-- The four conditional-kernel clauses introduce no further obligation. -/
theorem U6_1b_iff_coupling_reconstruction : U6_1b ↔
    ∀ p : Bool, PreliminaryCoupling p (preliminaryLaw p) ∧
      ∃ reconstruct : WallSystem → AuxiliaryField, Measurable reconstruct ∧
        ∀ᵐ x ∂preliminaryLaw p, reconstruct x.2 = x.1 := by
  constructor
  · intro h p
    exact ⟨(h p).1, (h p).2.2.2.2.2⟩
  · intro h p
    obtain ⟨hP, hR⟩ := h p
    obtain ⟨hw, hm, hl, hs⟩ := preliminary_kernels hP
    exact ⟨hP, hw, hm, hl, hs, hR⟩

/-- This also applies when the chosen coupling has extra properties,
such as fairness: only its specification is consumed here. -/
theorem assemble_from_selected_spec
    (hP : ∀ p, PreliminaryCoupling p (preliminaryLaw p))
    (hR : ∀ p Q, PreliminaryCoupling p Q →
      ∃ R : WallSystem → AuxiliaryField, Measurable R ∧ ∀ᵐ x ∂Q, R x.2 = x.1) :
    U6_1b :=
  U6_1b_iff_coupling_reconstruction.mpr fun p =>
    ⟨hP p, hR p (preliminaryLaw p) (hP p)⟩

end CriticalFK.P203
