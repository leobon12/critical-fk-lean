import CriticalFK.S05DefsFiltration

/-! Strict inheritance in actual prime coordinates, including the access
filter. Equality of physical images alone does not identify an access. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def primeAccess (f : ℂ → ℂ) (p : ℂ) : Filter ℂ :=
  Filter.map f (𝓝[IGBlueprint.D] p)

def prefixMeasure (c : Component D) (i : Bool) (h : ℝ) : Measure ℂ :=
  (c.boundary.restrict (c.prime i '' Icc 0 h)).map c.chart

def relativeChart (a b : Component D) : ℂ → ℂ :=
  radialExtension (inverseChart a.chart ∘ b.chart)

def ClosureProperty (e : E) (S : ℕ → ℝ≥0) : Prop :=
  (∀ n c, e.remaining (S n) = some c →
    ContinuousOn c.chart (Metric.closedBall 0 1) ∧
    c.chart '' Metric.closedBall 0 1 = closure (c.chart '' IGBlueprint.D)) ∧
  (∀ n c, e.offspring n = some c →
    ContinuousOn c.chart (Metric.closedBall 0 1) ∧
    c.chart '' Metric.closedBall 0 1 = closure (c.chart '' IGBlueprint.D)) ∧
  ∀ n m a b, S n ≤ S m → e.remaining (S n) = some a →
    e.remaining (S m) = some b → ContinuousOn (relativeChart a b) (Metric.closedBall 0 1)

/-- L4.8, clause 1, p.44. "Unhit, in correct access in the subsequent prime frontiers"
is said in the coordinates of the starting disk: the later trace, read inside that
disk, does not come near the prefix. The physical image may still be reached from the
OTHER side at a cut point of the old hull; the paper does not deny it. -/
def PrefixInheritance (e : E) (S : ℕ → ℝ≥0) : Prop :=
  ∀ n i t h η, Survives e t → 0 < h →
  Protected e.lengths i (S n) t h η →
  ∀ a, e.remaining (S n) = some a →
  ∀ u ∈ Icc (S n) t, ∃ b, e.remaining u = some b ∧
    (∀ q ∈ Icc 0 h, b.point i q = a.point i q ∧
      primeAccess b.chart (b.prime i q) = primeAccess a.chart (a.prime i q)) ∧
    Disjoint (a.prime i '' Icc 0 h) (closure (IGBlueprint.D ∩ a.chart ⁻¹'
      (e.geometry.full '' Ioc (e.geometry.complete (S n)) (e.geometry.complete u)))) ∧
    prefixMeasure a i h = prefixMeasure b i h

def ApertureInheritance (e : E) (S : ℕ → ℝ≥0) : Prop :=
  ∀ k c, e.offspring k = some c → Survives e c.time →
  0 < c.perimeter ∧ c.perimeter = |sideValue (jump e.lengths c.time) c.side| ∧
  c.image 0 = c.root ∧ c.image c.perimeter = c.root ∧
  ContinuousOn c.image (Icc 0 c.perimeter) ∧
  (volume.restrict (Ico (0 : ℝ) c.perimeter)).map c.prime = c.boundary ∧
  c.image '' Icc 0 c.perimeter = c.chart '' S04.boundaryCircle ∧
  sideValue (jump e.lengths c.time) (!c.side) = 0 ∧
  (c.positive = true ↔ 0 < sideValue (jump e.lengths c.time) c.side) ∧
  (c.positive = true → ∀ b, e.remaining c.time = some b →
    ∀ h ∈ Icc (sideValue (pre e.lengths c.time) c.side)
        (sideValue (e.lengths.val c.time) c.side),
      b.point c.side h = c.image (h - sideValue (pre e.lengths c.time) c.side)) ∧
  (c.positive = false → ∀ n a h, S n < c.time →
    e.remaining (S n) = some a → 0 < h →
    h < sideValue (e.lengths.val (S n)) c.side →
    h ∈ aperture e.lengths c.side c.time →
    StrictBetween e.lengths c.side (S n) c.time h →
      a.point c.side h = c.image (h - sideValue (e.lengths.val c.time) c.side) ∧
      primeAccess a.chart (a.prime c.side h) =
        primeAccess c.chart (c.prime (h - sideValue (e.lengths.val c.time) c.side)))

def HorizontalMatches (e : E) : Prop :=
  ∀ k l a b, e.offspring k = some a → e.offspring l = some b →
  a.side = b.side → a.positive = true → b.positive = false →
  a.time < b.time → Survives e b.time →
  ∀ h ∈ aperture e.lengths a.side a.time ∩ aperture e.lengths b.side b.time,
  StrictBetween e.lengths a.side a.time b.time h →
    a.image (h - sideValue (pre e.lengths a.time) a.side) =
      b.image (h - sideValue (e.lengths.val b.time) b.side) ∧
    ∀ c, e.remaining a.time = some c →
      primeAccess c.chart (c.prime a.side h) =
        primeAccess b.chart (b.prime (h - sideValue (e.lengths.val b.time) b.side))

/-- Only deterministic times and length stopping jumps enter the countable
starting family; no future-dependent largest-jump selection is admitted. -/
def AdmissibleStates (P : Measure E) (S : ℕ → E → ℝ≥0) : Prop :=
  ∀ n, (∃ t, S n = fun _ => t) ∨
    (IsCompletedLengthStop P (S n) ∧ ∀ᵐ e ∂P,
      Survives e (S n e) → SelectedJump e (S n e))

def StackRule (e : E) (S : ℕ → ℝ≥0) : Prop :=
  ClosureProperty e S ∧ PrefixInheritance e S ∧ ApertureInheritance e S ∧
    HorizontalMatches e

def SeamEquality (e : E) : Prop :=
  ∀ n c, e.offspring n = some c → c.positive = true → Survives e c.time →
  ∀ b, e.remaining c.time = some b →
  ∀ a d : ℝ, 0 < a → a < d → d < c.perimeter →
    let I := c.image '' Icc a d
    ((c.boundary.restrict (c.prime '' Icc a d)).map c.chart).restrict I =
      ((b.boundary.restrict (b.prime c.side ''
        Icc (sideValue (pre e.lengths c.time) c.side + a)
            (sideValue (pre e.lengths c.time) c.side + d))).map b.chart).restrict I

/-- Deterministic first contact with a previously untouched open old arc. -/
structure FreshBoundaryContact where
  trace : C(unitInterval, ℂ)
  arc : C(unitInterval, ℂ)
  contact : unitInterval
  arc_injective : Function.Injective arc
  arc_boundary : ∀ u, arc u ∈ S04.boundaryCircle
  trace_in_disk : ∀ u, trace u ∈ Metric.closedBall 0 1
  trace_source : trace 0 ∈ S04.boundaryCircle
  fresh : Disjoint (trace '' Ico 0 contact) (range arc)
  hit : trace contact = arc 0
  positive_time : 0 < contact

/-- The access approached through the specified inside collar of an old arc.
This refers to a single transmitted interval, not all accesses to its image. -/
def CollarAccess (f : ℂ → ℂ) (arc : unitInterval → ℂ) (p : ℂ) : Prop :=
  p ∈ S04.boundaryCircle ∧
  Tendsto (fun z : ℝ × ℝ => inverseChart f
    ((z.2 : ℂ) * arc ⟨max 0 (min 1 z.1), by constructor <;> simp⟩))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 p)

example (e : E) (S : ℕ → ℝ≥0) (h : StackRule e S) : HorizontalMatches e := h.2.2.2
example (c : Component D) (i : Bool) (h : ℝ) :
    prefixMeasure c i h = (c.boundary.restrict (c.prime i '' Icc 0 h)).map c.chart := rfl

end CriticalFK.S05
