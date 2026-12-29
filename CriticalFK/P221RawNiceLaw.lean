import CriticalFK.P221RawNice
import CriticalFK.P201Main

noncomputable section
open MeasureTheory IGBlueprint
namespace CriticalFK.P221
open S10

theorem wall_rawNice_of (h1 : U6_1a) (h2 : P6_1) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) → RawNice (P211.sideNode J W s) :=
  wall_rawNice_of_composition h1 h2 (P201.U6_2a_of h1)

end CriticalFK.P221
