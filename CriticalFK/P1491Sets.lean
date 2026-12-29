import CriticalFK.P1491Defs

/-! P1491: what the limit gives for the near and the far pieces of a sequence of samples (`MainSets`, `StartSets`): two disjoint connected
compact sets in the limit disc, and finite incidences with the rim of the disk in use. All connected sets of the finite maps are made
from these by `P1491.thicken` (`P1491Main`, `P1491Start`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

section Tends
variable {X : ℕ → Type*} {Y : Type*} [PseudoMetricSpace Y]

/-- In the chart the sets `A n` come close to `Q` from inside: every limit point lies in `Q`. -/
def Tends (A : ∀ n, Set (X n)) (h : ∀ n, X n → Y) (Q : Set Y) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ A n, ∃ u ∈ Q, dist (h n p) u < ε

/-- The sets `A n` keep a distance from `Q`. -/
def Away (A : ∀ n, Set (X n)) (h : ∀ n, X n → Y) (Q : Set Y) : Prop :=
  ∃ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ A n, ∀ u ∈ Q, ε ≤ dist (h n p) u

/-- The sets `A n` and `B n` keep a distance from each other. -/
def Apart2 (A B : ∀ n, Set (X n)) (h : ∀ n, X n → Y) : Prop :=
  ∃ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ A n, ∀ q ∈ B n, ε ≤ dist (h n p) (h n q)

/-- The sets `A n` do not shrink to a point. -/
def Spread (A : ∀ n, Set (X n)) (h : ∀ n, X n → Y) : Prop :=
  ∃ ε > 0, ∀ᶠ n in atTop, ∃ p ∈ A n, ∃ q ∈ A n, ε ≤ dist (h n p) (h n q)
end Tends

/-- The incidences of near and far pieces with the disk in use, which are not metric. -/
structure RimFacts (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2) : Prop where
  sub : (usedDisk red e r y J).cell ⊆ (Coloured.interiorAt red J).cell
  near : closure (nearMain red e r P y J) ∩ (usedDisk red e r y J).cell ⊆ usedArc red e r y J univ
  far : closure (farMain red e r P y J) ∩ (usedDisk red e r y J).cell ⊆ usedArc red e r y J univ
  outer : closure ((Coloured.interiorAt red J).cell \ (usedDisk red e r y J).cell) ∩ (usedDisk red e r y J).cell ⊆ usedArc red e r y J univ
  arc_near : IsConnected (nearArc red e r P y J 5)
  arc_far : IsConnected (beyond red e r P y J 8)
  touch : (closure (farMain red e r P y J) ∩ beyond red e r P y J 8).Nonempty

/-- The limit sets of the main half, along a sequence. -/
structure MainSets (red : Bool) (e : PassageCase) (ρ : ℕ → ℝ) (y : ℕ → TargetedSample) (J : ∀ n, JoinedDisk (y n).main.1 (y n).main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (D N F : Set ST1.Sphere) : Prop where
  compact_near : IsCompact N
  conn_near : IsConnected N
  sub_near : N ⊆ D
  compact_far : IsCompact F
  conn_far : IsConnected F
  sub_far : F ⊆ D
  disj : Disjoint N F
  wall : ∀ᶠ n in atTop, e.kind = .initialWall →
    closure (farMain red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n)) ⊆ (Coloured.interiorAt red (J n)).cell
  near_cell : ∀ᶠ n in atTop, closure (nearMain red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n)) ⊆ (Coloured.interiorAt red (J n)).cell
  near : Tends (fun n => closure (nearMain red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n))) h N
  far : Tends (fun n => closure (farMain red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n)) ∩ (Coloured.interiorAt red (J n)).cell) h F
  spread_near : Spread (fun n => closure (nearMain red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n))) h
  spread_far : Spread (fun n => closure (farMain red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n)) ∩ (Coloured.interiorAt red (J n)).cell) h
  /-- With a disk in use: its rim within `4 v P` of the label tends to `N`, within `8 v P` it stays away from `F`, beyond `5 v P` from `N`. -/
  arc : e.hasHelper = true → Tends (fun n => nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 4) h N
  arc_far : e.hasHelper = true → Away (fun n => nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 8) h F
  arc_near : e.hasHelper = true → Away (fun n => beyond red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 5) h N
  rim : e.hasHelper = true → ∀ᶠ n in atTop, RimFacts red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n)

/-- The limit sets of beginning and end of an exploration; `o n` is the slot of the label. -/
structure StartSets {N' : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N' n)} (e : PassageCase) (ρ : ℕ → ℝ) (G : ∀ n, DrawnTrace (M n)) (o : ℕ → ℕ)
    (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere) (D N F : Set ST1.Sphere) : Prop where
  compact_near : IsCompact N
  conn_near : IsConnected N
  sub_near : N ⊆ D
  compact_far : IsCompact F
  conn_far : IsConnected F
  sub_far : F ⊆ D
  disj : Disjoint N F
  near_cell : ∀ᶠ n in atTop, closure (nearStart e (ρ n) (unitPerimeter (ρ n)) (G n)) ⊆ ((G n).state 0).cell
  far_cell : ∀ᶠ n in atTop, closure (farStart e (ρ n) (G n)) ⊆ ((G n).state 0).cell
  arc_cell : ∀ᶠ n in atTop, (startArc e (unitPerimeter (ρ n)) (G n) (o n) 4).Nonempty
  near : Tends (fun n => closure (nearStart e (ρ n) (unitPerimeter (ρ n)) (G n))) h N
  arc : Tends (fun n => startArc e (unitPerimeter (ρ n)) (G n) (o n) 4) h N
  far : Tends (fun n => closure (farStart e (ρ n) (G n))) h F
  /-- `F` reaches the rim at a distance from the label. -/
  touch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ b ∈ ((G n).state 0).arc (o n) {i | (e.regime.D : ℝ) * unitPerimeter (ρ n) ≤ i}, ∃ u ∈ F, dist (h n b) u < ε
  arc_far : Away (fun n => startArc e (unitPerimeter (ρ n)) (G n) (o n) 6) h F
  arc_near : Away (fun n => startBeyond e (unitPerimeter (ρ n)) (G n) (o n) 6) h N

end CriticalFK.P1491
