import CriticalFK.S10DefsWalls

/-! Distributional side traces and real lifts, pp. 88–90. The lift is fixed
by a retained side trace, never by independent choices on different collars. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def sleeveBump (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then Real.exp (-(t * (1 - t))⁻¹) else 0

def sleeveWidth (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ) - 2)

/-- Annulus 1-2ε < |z| < 1-ε; the factor 1/|z| cancels polar area.
The compact support lies strictly INSIDE the disk for every n. -/
def sleeveDensity (n : ℕ) (ψ : ℝ → ℝ) (z : ℂ) : ℝ :=
  sleeveBump ((1 - ‖z‖) / sleeveWidth n - 1) * ψ z.arg /
    (sleeveWidth n * ‖z‖ * ∫ t : ℝ, sleeveBump t)

def sleeveTest (n : ℕ) (ψ : ℝ → ℝ) : Test dWin := asTest dWin (sleeveDensity n ψ)

def AngularTest (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo (-Real.pi) Real.pi

/-- Push only the compact sleeve test through the side chart. This also works
for the side containing infinity: sufficiently thin boundary sleeves avoid the
chart pole. Pulling the entire distribution through a pole would be incorrect. -/
def transportedSleeve (U : Window) (f : SphereMap) (θ : ℝ)
    (n : ℕ) (ψ : ℝ → ℝ) : Test U :=
  let g := localCoord (InverseOn f disc)
  asTest U (fun z => if pt z ∈ f '' disc then
    sleeveDensity n ψ (cis (-θ) * g z) * ‖deriv g z‖ ^ 2 else 0)

/-- All rotations remove any exceptional point at the argument branch cut. -/
def AngularTrace {U : Window} (h : Fld U) (f : SphereMap) (c : ℝ) : Prop :=
  ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
    Tendsto (fun n => h (transportedSleeve U f θ n ψ))
      atTop (𝓝 (c * ∫ t, ψ t))

def sideChart (W : Wall) (s : Side) : SphereMap :=
  Classical.epsilon (fun f => Extended f disc (W.side s) ∧ InjOn f (closure disc))

def LiftAtWall (J : AuxiliaryField) (W : Wall) (h : PlaneField) : Prop :=
  IsRealLift J h ∧ ∀ s, AngularTrace h (sideChart W s) (W.datum s)

def liftAtWall (J : AuxiliaryField) (W : Wall) : PlaneField :=
  Classical.epsilon (LiftAtWall J W)

/-- Actual level in ONE retained real distribution. It need not be the small
residue stored with the wall. This distinction is essential at the period cut. -/
def IsActualLevel (h : PlaneField) (W : Wall) (c : ℝ) : Prop :=
  (∃ k : ℤ, c = integerHeight W.level + (k : ℝ) * commonPeriod) ∧
    ∀ s, AngularTrace h (sideChart W s) (sideHeight c s)

def actualLevel (h : PlaneField) (W : Wall) : ℝ := Classical.epsilon (IsActualLevel h W)

def CompatibleSystem (J : AuxiliaryField) (S T : WallSystem) : Prop :=
  ∀ W V, Occurs S W → Occurs T V → NoCrossing W V ∧
    ∀ s, TouchesFrom W V s → actualLevel (liftAtWall J V) W = V.datum s

example (J : AuxiliaryField) (W : Wall) (h : PlaneField)
    (hh : LiftAtWall J W h) : IsRealLift J h := hh.1
example (n : ℕ) : 0 < sleeveWidth n := by
  unfold sleeveWidth
  positivity

end CriticalFK.S10
