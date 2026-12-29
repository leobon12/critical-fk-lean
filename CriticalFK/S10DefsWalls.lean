import CriticalFK.S10DefsField
import CriticalFK.ST3Loops

/-! S10, pp. 86–92: signed walls. The underlying unrooted loop is ST3's
object; a point in the designated left side records its orientation. Different
side points encode the same marked wall and are compared geometrically. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

structure Wall where
  loop : ST3.Loop
  leftPoint : Sph
  level : ℤ

instance : MeasurableSpace Wall :=
  MeasurableSpace.comap (fun W : Wall => (W.loop, W.leftPoint, W.level)) inferInstance

def Wall.left (W : Wall) : Region := connectedComponentIn W.loop.traceᶜ W.leftPoint
def Wall.right (W : Wall) : Region := W.loop.traceᶜ \ W.left
def Wall.side (W : Wall) (s : Side) : Region := s.select W.left W.right
def Wall.datum (W : Wall) (s : Side) : ℝ := sideHeight (integerHeight W.level) s

def Wall.Valid (W : Wall) : Prop := W.loop.IsSimple ∧ W.leftPoint ∉ W.loop.trace
def SameWall (W V : Wall) : Prop :=
  W.loop = V.loop ∧ W.left = V.left ∧ W.level = V.level

abbrev WallSystem := ℕ → Option Wall

def Occurs (S : WallSystem) (W : Wall) : Prop := ∃ n, S n = some W
def SameSystem (S T : WallSystem) : Prop :=
  (∀ W, Occurs S W → ∃ V, Occurs T V ∧ SameWall W V) ∧
  (∀ V, Occurs T V → ∃ W, Occurs S W ∧ SameWall W V)

def WallParity (p : Bool) (W : Wall) : Prop := W.level % 2 = if p then 0 else 1

def ValidSystem (p : Bool) (S : WallSystem) : Prop :=
  (∀ W, Occurs S W → W.Valid ∧ WallParity p W ∧ 0 ≤ W.level ∧ W.level < 4) ∧
  (∀ n m W V, S n = some W → S m = some V → W.loop = V.loop → n = m) ∧
  (∀ ε > 0, {n | ∃ W, S n = some W ∧ ε ≤ W.loop.diameter}.Finite) ∧
  ∀ W V, Occurs S W → Occurs S V → W.loop ≠ V.loop →
    Disjoint W.loop.trace V.loop.trace

/-- Exact multiplicities, not an arbitrary replacement of the loop space. -/
def Enumerates (S : WallSystem) (Γ : ST3.LoopCollection) : Prop :=
  ∀ L : ST3.NonconstantLoop,
    (Γ.multiplicity L : ℕ∞) = {n | ∃ W, S n = some W ∧ W.loop = L.val}.encard

def unmarked (S : WallSystem) : ST3.LoopCollection := Classical.epsilon (Enumerates S)

/-- Locally visible directed portions. The side is retained on the open arc;
there is deliberately no claim about grouping distinct arcs outside U. -/
def LocalPortion (U : Region) (S : WallSystem) (a : Curve) (c : ℤ)
    (left : Region) : Prop :=
  a.Nontrivial ∧ a.openTrace ⊆ U ∧
  ∃ W, Occurs S W ∧ a.trace ⊆ W.loop.trace ∧ c = W.level ∧
    ∀ z ∈ a.openTrace, ∃ V : Region, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      left ∩ V = W.left ∩ V

def SameLocalWalls (U : Region) (S T : WallSystem) : Prop :=
  ∀ a c left, LocalPortion U S a c left ↔ LocalPortion U T a c left

def NoCrossing (W V : Wall) : Prop :=
  W.loop.trace ⊆ closure V.left ∨ W.loop.trace ⊆ closure V.right

def TouchesFrom (W V : Wall) (s : Side) : Prop :=
  (W.loop.trace ∩ V.loop.trace).Nonempty ∧
    ∃ a : Curve, a.Nontrivial ∧ a.trace ⊆ W.loop.trace ∧ a.openTrace ⊆ V.side s

def CompatibleWalls (S T : WallSystem) : Prop :=
  ∀ W V, Occurs S W → Occurs T V → NoCrossing W V ∧
    ∀ s, TouchesFrom W V s → integerHeight W.level = V.datum s

/-- Quotient out enumeration and the auxiliary point used to specify a side.
Dirac conditional laws are asserted on this physical configuration space. -/
def WallConfiguration := Quot (fun S T : WallSystem => SameSystem S T)
def configuration : WallSystem → WallConfiguration := Quot.mk _
instance : MeasurableSpace WallConfiguration :=
  MeasurableSpace.map configuration inferInstance

example (W : Wall) : SameWall W W := ⟨rfl, rfl, rfl⟩
example : ValidSystem false (fun _ => none) := by
  simp [ValidSystem, Occurs]
example (W : Wall) : W.datum .right = integerHeight W.level + heightGap := by
  simp [Wall.datum, sideHeight, Side.sign]

end CriticalFK.S10
