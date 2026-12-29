import CriticalFK.P1024Plan
import CriticalFK.P208Campbell
import CriticalFK.P38PlaneExhaustion
import CriticalFK.P203MixedValidity

/-! Local interfaces for simultaneous two-sided angular traces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1085
open S10 P203

/-- One representative, shared by the two sides. Initial sleeve tests may
be junk; convergence only uses the eventual collar inside the window. -/
def LocalLiftAtWall (U : Window) (J : LocalAuxiliaryField U) (W : S10.Wall) : Prop :=
  ∃ h : Fld U, IsRealLift J h ∧
    ∀ s, AngularTrace h (sideChart W s) (W.datum s)

def LocalTraceSystem (n : ℕ) (J : LocalAuxiliaryField (fieldBall n))
    (S : WallSystem) : Prop :=
  ∀ W, Occurs S W → W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) →
    LocalLiftAtWall (fieldBall n) J W

end CriticalFK.P1085
