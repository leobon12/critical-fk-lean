import CriticalFK.P70Units
import CriticalFK.P70Transport
import CriticalFK.P70Perimeters
import CriticalFK.P70SourceIsom
import CriticalFK.P70Duality
import CriticalFK.P70InterfaceCircle

/-! Unconditional proofs of the units and occurrence Tutte correspondence,
including Euler loop counts, flag perimeters, and circle interface traces. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

theorem tutte_local_occurrences {n : ℕ+} (M : Decorated n) :
    Fintype.card (TutteTriangle M) = 2 * (n : ℕ) ∧
    (∀ q : TutteTriangle M,
      (Finset.univ.filter (fun t : Flag n => triangleOf M t = q)).card = 2) ∧
    (∀ a : TutteSide M, tutteNext M (tutteNext M (tutteNext M a)) = a) ∧
    Function.Involutive (tutteFlip M) ∧
    (∀ a : TutteSide M, tutteFlip M a ≠ a) :=
  ⟨triangle_card M, triangle_has_two_flags M, tutteNext_cube M,
    tutteFlip_involutive M, tutteFlip_ne M⟩

theorem tutte_interface_incidence {n : ℕ+} (M : Decorated n)
    (L : Interface M.1.val M.2) :
    0 < bluePerimeter M L + redPerimeter M L ∧
      (Finset.univ.filter (fun t : Flag n =>
        (interfaceGraph M.1.val M.2).connectedComponentMk t = L)).card =
        2 * (bluePerimeter M L + redPerimeter M L) :=
  ⟨interface_perimeter_positive M L, interface_flags_count M L⟩

theorem U3_tutte_of : CriticalFK.S03.U3_tutte := by
  constructor
  · intro n
    refine ⟨tutteEquiv n, fun M => ⟨tutteForward_relation M, ?_⟩⟩
    change sphereLoops (tutteForward n M).val = _
    rw [tutteForward_representative, tutteSphere_loops]
    exact interfaceCount_ell (representative M)
  · intro n M
    refine ⟨interfaceCount_ell M, ell_euler M, fun L => ?_⟩
    exact ⟨interface_perimeter_positive M L, interface_flags_count M L, ⟨interfaceCircle M L⟩⟩

#check (U3_units_of : CriticalFK.S03.U3_units)
#check (U3_tutte_of : CriticalFK.S03.U3_tutte)
#print axioms U3_units_of
#print axioms U3_tutte_of
end CriticalFK.P70
