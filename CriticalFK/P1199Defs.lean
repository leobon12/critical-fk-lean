import CriticalFK.P1139
import CriticalFK.P1138
import CriticalFK.P1140Plan
import CriticalFK.P1091Small

/-! P1199: the facts about the walls inside a ball which identify the carpets with the canonical layers. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1199
open S10 P202 P209 P38 P203 P1139

/-- The canonical layer in `V` with height `a` describes the walls of `S` on the side `t` of `W`. The
multiples of the period are given by `κ`. -/
structure At (S : WallSystem) (κ : Wall → ℤ) (W : Wall) (t : Side) (V : Window) (a : ℝ) (k : Fld V) : Prop where
  comp : ∀ j : ℤ, HeightCompatible ((j : ℝ) * commonPeriod) V a k
  small : SmallCarpet ⊤ (rootLayer V a k).trace
  trace : (rootLayer V a k).trace = pt ⁻¹' sideCarpet S W t
  child : ∀ i, CellIndex V (rootLayer V a k) i → ∃ q : Wall × Side, DirectChild S W t q.1 ∧
    q.1.side q.2 = onSphere (cell V (rootLayer V a k) i) ∧ q.1 = P1140.cellWall a V (rootLayer V a k) i ∧
    q.1.datum q.2 + (κ q.1 : ℝ) * commonPeriod = (rootLayer V a k).label i ∧
    q.1.datum q.2.opp + (κ q.1 : ℝ) * commonPeriod = a

/-- All the facts about the walls inside a ball which pass to the sphere, with one lift. -/
def Facts (n : ℕ) (J : LocalAuxiliaryField (fieldBall n)) (S : WallSystem) : Prop :=
  ∃ h : Fld (fieldBall n), IsRealLift J h ∧ ∃ κ : Wall → ℤ,
    ∀ W ∈ locW n S, ∀ t, pole ∉ W.side t →
      BoundaryHeight (sideWindow W t) (W.datum t + (κ W : ℝ) * commonPeriod) (restrictField (sideWindow W t) h) ∧
      At S κ W t (sideWindow W t) (W.datum t + (κ W : ℝ) * commonPeriod) (restrictField (sideWindow W t) h)

end CriticalFK.P1199
