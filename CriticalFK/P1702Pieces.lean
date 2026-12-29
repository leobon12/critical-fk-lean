import CriticalFK.P1702Sides

/-! P1702: the four facts about finite loops and orientation which are left of `P1637.SpatialFromPlaced`, each at one good sample
(`Ready`) and with no probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open I01 S48 P1637

/-- The interface around the disk at the address A of a finite map (it crosses the triangle outside of slot 0); the central loop if
there is no such disk. -/
def around (z : PalmSample) (A : S12.Address) : P1655.Ring z :=
  match finiteCaller z A with
  | some c => (ST1.interfaceGraph (ST1.representative z.2.1.1.1).1.val (ST1.representative z.2.1.1.1).2).connectedComponentMk c.disk.outerFlag
  | none => (markedLoop z).loop

section one
variable {Y : Type} [MeasurableSpace Y]

/-- The interface c of the finite map j, placed on the sphere. -/
def placedLoop (x : RawSurfaceData Y) (y : Y) (j : ℕ) (c : P1655.Ring (x.primary.finite j y)) : ST3.Loop :=
  ST3.loopOf (P1656.loopH (x.primary.finite j y) (x.primary.placement y j) c)
end one

/-- The placed central loops converge to the central loop of the sphere. -/
def CentralNear : Prop :=
  ∀ (Ω Z Y : Type) [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] (T : TreeSpace Ω) (Φ : FanSpace T Z)
    (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y), Ready Φ x q e y →
    Tendsto (fun j => ST3.dLoop (placedLoop x y j (markedLoop (x.primary.finite j y)).loop) (x.sphere y).2.1) atTop (𝓝 0)

/-- The placements have the orientation of the sphere from some size on. -/
def PlacedPositive : Prop :=
  ∀ (Ω Z Y : Type) [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] (T : TreeSpace Ω) (Φ : FanSpace T Z)
    (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y), Ready Φ x q e y →
    ∀ᶠ j in atTop, S09.PositivePlacement (x.finiteMarked j y).1 (x.primary.placement y j)

/-- The placed loop around the disk at a positive address below a root converges to the rim of the limit cell. -/
def ChildNear : Prop :=
  ∀ (Ω Z Y : Type) [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] (T : TreeSpace Ω) (Φ : FanSpace T Z)
    (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y), Ready Φ x q e y →
    ∀ (s : Bool) (a : List ℕ), a ≠ [] → Φ.positive ((q y).2.2 s) a = true → ∀ l : ST3.Loop, l.IsSimple →
      l.trace = S08.closureExtension (e y s) '' (Φ.view ((q y).2.2 s) a '' sphere 0 1) →
      Tendsto (fun j => ST3.dLoop (placedLoop x y j (around (x.primary.finite j y) (sideAddress s a))) l) atTop (𝓝 0)

/-- Both perimeters of the loop around the disk at a positive address below a root, in the unit of perimeter. -/
def ChildLength : Prop :=
  ∀ (Ω Z Y : Type) [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] (T : TreeSpace Ω) (Φ : FanSpace T Z)
    (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y), Ready Φ x q e y →
    ∀ (s : Bool) (a : List ℕ), a ≠ [] → Φ.positive ((q y).2.2 s) a = true →
      Tendsto (fun j => (S03.bluePerimeter (ST1.representative (x.primary.finite j y).2.1.1.1)
        (around (x.primary.finite j y) (sideAddress s a)) : ℝ) / x.primary.scale j) atTop (𝓝 ((q y).2.1 * Φ.size ((q y).2.2 s) a)) ∧
      Tendsto (fun j => (S03.redPerimeter (ST1.representative (x.primary.finite j y).2.1.1.1)
        (around (x.primary.finite j y) (sideAddress s a)) : ℝ) / x.primary.scale j) atTop (𝓝 ((q y).2.1 * Φ.size ((q y).2.2 s) a))

/-- Every placed loop which is not small is the central one or lies around a disk at one of finitely many positive addresses. -/
def LoopsCaptured : Prop :=
  ∀ (Ω Z Y : Type) [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] (T : TreeSpace Ω) (Φ : FanSpace T Z)
    (x : RawSurfaceData Y) (q : Y → Core Z) (e : Y → Bool → S08.SphereClosureMap) (y : Y), Ready Φ x q e y →
    ∀ ε > 0, ∃ F : Finset (Bool × List ℕ), (∀ i ∈ F, i.2 ≠ [] ∧ Φ.positive ((q y).2.2 i.1) i.2 = true) ∧
      ∀ᶠ j in atTop, ∀ c : P1655.Ring (x.primary.finite j y), c ≠ (markedLoop (x.primary.finite j y)).loop →
        (∀ i ∈ F, c ≠ around (x.primary.finite j y) (sideAddress i.1 i.2)) → (placedLoop x y j c).diameter ≤ ε

end CriticalFK.P1702
