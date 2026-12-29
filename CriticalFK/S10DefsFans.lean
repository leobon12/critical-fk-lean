import CriticalFK.S10DefsLayers
import IGBlueprint.Pockets

/-! S10 fans and their actual, field-selected, stopped half-layer tree.
No assertion about births, islands, or geometric stabilization is built into
these definitions. Those assertions are D6.6 and P6.7. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

/-- The shift of the pole of `discChord`; its imaginary part is positive. -/
def chordShift (x y : ℂ) : ℂ := Complex.I * (1 - y * (starRingEnd ℂ) x)

/-- The explicit chord chart of the unit disk, 0 ↦ x and ∞ ↦ y:
z ↦ y + (x - y) τ / (z + τ) with τ = i (1 - y x̄). Continuous in x, y and z together. -/
def discChord (x y : ℂ) : SphereMap :=
  translate y ∘ atInfinity (fun z => (x - y) * chordShift x y * z) ∘ invert ∘
    translate (chordShift x y)

/-- One closed-disk chart for each Jordan window, chosen before the ends; the identity
for the disk itself. -/
def baseChart (U : Window) : SphereMap :=
  if U = dWin then id
  else Classical.epsilon fun f => Extended f disc (onSphere U) ∧ InjOn f (closure disc)

/-- The chord chart depends on the ends x, y only through the explicit formula.
Repair: before, it was one arbitrary choice for EACH pair of ends,
so its dilation was not a measurable function of the ends, and no almost sure statement
about `branch` followed for the sampled ends of Section 6. For a Jordan window and two
different boundary points it is a chord chart, injective up to the boundary:
`chordChart_strip` in `S10ChecksChart.lean`. Other windows keep the old choice. -/
def chordChart (U : Window) (x y : Sph) : SphereMap :=
  if JordanDisk (onSphere U) then
    baseChart U ∘ discChord (value (InverseOn (baseChart U) (closure disc) x))
      (value (InverseOn (baseChart U) (closure disc) y))
  else Classical.epsilon fun f => ChordChart f (onSphere U) x y

/-- The centered physical level-c line, with adjacent weights exactly -1,-1. -/
def branch (U : Window) (c : ℝ) (x y : Sph) (h : Fld U) : Curve :=
  let f := chordChart U x y
  (graphPath 4 (Word.adjacent (-1) (-1))
    (pullAdd hWin (localCoord f) (fun _ => -(c * heightGap)) h)).map f

/-- Fixed before the fresh field is sampled. Random ordinary lists are mixtures
of these fixed lists independent of that filling. -/
def OrdinaryTargets (U : Window) (x : Sph) (y : ℕ → Sph) : Prop :=
  x ∈ frontier (onSphere U) ∧ Function.Injective y ∧
  (∀ n, y n ∈ frontier (onSphere U) ∧ y n ≠ x) ∧
  closure (Set.range y) = frontier (onSphere U)

def fan (U : Window) (c : ℝ) (x : Sph) (y : ℕ → Sph) (h : Fld U) : ℕ → Curve :=
  fun n => branch U c x (y n) h

def InteriorExcursion (U : Window) (p a : Curve) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ a = p.part s t ∧
    a.start ∈ frontier (onSphere U) ∧ a.finish ∈ frontier (onSphere U) ∧
    a.openTrace ⊆ onSphere U

def fanExcursions (U : Window) (p : ℕ → Curve) : Set Curve :=
  {a | ∃ n, InteriorExcursion U (p n) a}

def fanTrace (U : Window) (p : ℕ → Curve) : Region :=
  closure (frontier (onSphere U) ∪ ⋃ a ∈ fanExcursions U p, a.trace)

def MeetsOnlyOnCommonPrefix (p q : Curve) : Prop :=
  ∀ z ∈ p.trace ∩ q.trace, p.between p.start z = q.between q.start z

def FanCrosscuts (U : Window) (p : ℕ → Curve) : Prop :=
  (∀ a ∈ fanExcursions U p, Crosscut (onSphere U) a) ∧
  (∀ a ∈ fanExcursions U p, ∀ b ∈ fanExcursions U p,
    a.trace = b.trace ∨ Disjoint a.openTrace b.openTrace) ∧
  (∀ ε > 0, {T : Region | ∃ a ∈ fanExcursions U p,
    T = a.trace ∧ ε ≤ sDiam T}.Finite)

/-- Raw node data. `present` excludes invalid component addresses, while
`active` is the stopping rule at c±2, not a claimed probability estimate. -/
structure HalfNode where
  domain : Window
  mean : ℝ
  field : Fld domain
  present : Bool
  active : Bool

def rootNode (U : Window) (c : ℝ) (h : Fld U) : HalfNode := ⟨U, c, h, true, true⟩

def nextHalf (c : ℝ) (N : HalfNode) (i : ℕ) : HalfNode :=
  let A := halfLayer N.domain N.mean N.field
  let V := cell N.domain A i
  let d := A.label i / heightGap
  let live := N.present = true ∧ N.active = true ∧ CellIndex N.domain A i
  ⟨V, d, restrictField V N.field, decide live,
    decide (live ∧ d ≠ c - 2 ∧ d ≠ c + 2)⟩

def sweepNode (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) : HalfNode :=
  a.foldl (nextHalf c) (rootNode U c h)

def activeAreaSet (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) : Set ℂ :=
  ⋃ a : List ℕ, ⋃ (_ : a.length = n),
    ⋃ (_ : (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true),
      points (sweepNode U c h a).domain

def drawnHalfLayers (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) : Set ℂ :=
  closure (frontier (points U) ∪ ⋃ a : List ℕ, ⋃ (_ : a.length < n),
    ⋃ (_ : (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true),
      (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
        (sweepNode U c h a).field).trace)

def IsReturn (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) : Prop :=
  a ≠ [] ∧ Even a.length ∧ (sweepNode U c h a).present = true ∧
    (sweepNode U c h a).mean = c

def IsTerminal (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) : Prop :=
  (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = false

def UniformActiveMesh (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a : List ℕ, a.length = n →
    (sweepNode U c h a).present = true → (sweepNode U c h a).active = true →
      Metric.diam (closure (points (sweepNode U c h a).domain)) < ε

def StageNullFamily (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ n : ℕ, ∀ ε > 0,
    {a : List ℕ | a.length = n ∧ (sweepNode U c h a).present = true ∧
      ε ≤ Metric.diam (closure (points (sweepNode U c h a).domain))}.Finite

example (U : Window) (c : ℝ) (h : Fld U) :
    (sweepNode U c h []).domain = U := rfl
example (U : Window) (c : ℝ) (h : Fld U) : ¬ IsReturn U c h [] := by
  simp [IsReturn]
example (U : Window) (c : ℝ) (h : Fld U) :
    (sweepNode U c h []).active = true := rfl

end CriticalFK.S10
