import MoT.LevBasic
import MoT.SrfPoisson

/-! Raw, theorem-free records for §§4.4–4.5. Disk objects are parameters:
S04 owns their fields, measures and laws. Side `false` is side 1, `true`
is side 2. ONE convention everywhere: side 1 is the boundary arc which runs
COUNTERCLOCKWISE from the tip to the target, that is, clockwise from the target
back to the tip; in the half-plane chart (tip 0, target ∞) it is the POSITIVE
half-line, on the right of the tip. A prime occurrence is retained even when its physical image agrees
with another occurrence. No probability or geometric regularity is a field
of these records. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def Subcritical (γ : ℝ) : Prop := 0 < γ ∧ 8 / 3 < γ ^ 2 ∧ γ < 2
def kappa (γ : ℝ) : ℝ := γ ^ 2
def index (γ : ℝ) : ℝ := 4 / kappa γ
def drift (γ : ℝ) : ℝ := 2 / γ - γ / 2
def charge (γ : ℝ) : ℝ := 2 / γ + γ / 2
def dualKappa (γ : ℝ) : ℝ := 16 / kappa γ
def trunkWeight (γ : ℝ) : ℝ := dualKappa γ / 2 - 3
def jumpCoefficient (γ : ℝ) (positive : Bool) : ℝ :=
  if positive then -Real.cos (Real.pi * index γ) / 2 else 1 / 2
def truncationDrift (γ : ℝ) : ℝ :=
  (1 + Real.cos (Real.pi * index γ)) / (2 * (index γ - 1))
def countRate (γ ε : ℝ) : ℝ :=
  -Real.cos (Real.pi * index γ) / index γ *
    (1 - (2 : ℝ) ^ (-index γ)) * ε ^ (-index γ)

abbrev Split := ℝ × ℝ
def positiveSplits : Set Split := {z | 0 < z.1 ∧ 0 < z.2}
def sideValue (z : Split) (i : Bool) : ℝ := if i then z.2 else z.1
def total (z : Split) : ℝ := z.1 + z.2
abbrev LengthPath := {z : ℝ≥0 → Split // IsCadlag z}

/-- Evaluation sigma-algebra on càdlàg paths; its equality with the J1 Borel
sigma-algebra is a separate statement, not a structure assumption. -/
instance : MeasurableSpace LengthPath := inferInstanceAs
  (MeasurableSpace {z : ℝ≥0 → Split // IsCadlag z})

def pre (z : LengthPath) (t : ℝ≥0) : Split := Function.leftLim z.val t
def jump (z : LengthPath) (t : ℝ≥0) : Split := z.val t - pre z t
def stoppedPath (z : LengthPath) (t : ℝ≥0) : ℝ≥0 → Split := fun s => z.val (min s t)
def apertureLow (z : LengthPath) (i : Bool) (t : ℝ≥0) : ℝ :=
  min (sideValue (pre z t) i) (sideValue (z.val t) i)
def apertureHigh (z : LengthPath) (i : Bool) (t : ℝ≥0) : ℝ :=
  max (sideValue (pre z t) i) (sideValue (z.val t) i)
def aperture (z : LengthPath) (i : Bool) (t : ℝ≥0) : Set ℝ :=
  Ioo (apertureLow z i t) (apertureHigh z i t)

/-- The start is a post face. Both faces at every subsequent time are tested. -/
def Protected (z : LengthPath) (i : Bool) (s t : ℝ≥0) (h η : ℝ) : Prop :=
  s ≤ t ∧ 0 < η ∧ h + η ≤ sideValue (z.val s) i ∧
  ∀ u ∈ Ioc s t, h + η ≤ apertureLow z i u

def StrictBetween (z : LengthPath) (i : Bool) (s t : ℝ≥0) (h : ℝ) : Prop :=
  s < t ∧ ∀ u ∈ Ioo s t, h < apertureLow z i u

def CompactSurvival (z : LengthPath) (T : ℝ≥0∞) (t : ℝ≥0) (δ R : ℝ) : Prop :=
  0 < δ ∧ δ < R ∧ (t : ℝ≥0∞) < T ∧
  ∀ s ∈ Icc 0 t, ∀ i, sideValue (z.val s) i ∈ Icc δ R ∧
    sideValue (pre z s) i ∈ Icc δ R

/-- A charted component, with two prime-boundary parametrizations from target
back to tip. The raw extension need not yet be continuous. -/
structure Component (D : Type) where
  disk : D
  chart : ℂ → ℂ
  source : ℂ
  target : ℂ
  prime : Bool → ℝ → ℂ
  boundary : Measure ℂ

instance {D : Type} [MeasurableSpace D] : MeasurableSpace (Component D) :=
  MeasurableSpace.comap (fun c => (c.disk, c.chart, c.source, c.target,
    c.prime, c.boundary)) inferInstance

def Component.point {D : Type} (c : Component D) (i : Bool) (q : ℝ) : ℂ :=
  c.chart (c.prime i q)

/-- Endpoints 0 and perimeter remain different occurrences in this record;
their equality under `image` is an assertion, never a quotient convention. -/
structure PinchDisk (D : Type) where
  disk : D
  time : ℝ≥0
  side : Bool
  positive : Bool
  perimeter : ℝ
  root : ℂ
  chart : ℂ → ℂ
  prime : ℝ → ℂ
  boundary : Measure ℂ

instance {D : Type} [MeasurableSpace D] : MeasurableSpace (PinchDisk D) :=
  MeasurableSpace.comap (fun c => (c.disk, c.time, c.side, c.positive,
    c.perimeter, c.root, c.chart, c.prime, c.boundary)) inferInstance

def PinchDisk.image {D : Type} (c : PinchDisk D) (q : ℝ) : ℂ := c.chart (c.prime q)
abbrev Offspring (D : Type) := ℕ → Option (PinchDisk D)

def offspringMeasure {D : Type} [MeasurableSpace D] (c : Offspring D) :
    Measure (PinchDisk D) := MoT.pointMeasure c

/-- Raw full branch and CPI trunk in one fixed parent chart. Expanded time
includes complete loop tours. `complete` is the return/disconnection time
corresponding to a post-event quantum trunk time. -/
structure Geometry where
  full : ℝ≥0 → ℂ
  trunk : ℝ≥0 → ℂ
  driver : ℝ≥0 → ℝ
  force : ℝ≥0 → ℝ
  clock : ℝ≥0 → ℝ≥0
  complete : ℝ≥0 → ℝ≥0
  excursion : ℕ → Option (ℝ≥0 × ℝ≥0)

/-- Evaluations, with a flag for the continuity of each of the four paths which
are read at uncountably many times (trace, trunk, driver, force). Without the flag
a path is known at countably many times only. -/
instance : MeasurableSpace Geometry := MeasurableSpace.comap
  (fun g => (g.full, g.trunk, g.driver, g.force, g.clock, g.complete,
    g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
    decide (Continuous g.driver), decide (Continuous g.force))) inferInstance

structure Exploration (D : Type) where
  geometry : Geometry
  lengths : LengthPath
  lifetime : ℝ≥0∞
  remaining : ℝ≥0 → Option (Component D)
  offspring : Offspring D

instance {D : Type} [MeasurableSpace D] : MeasurableSpace (Exploration D) :=
  MeasurableSpace.comap (fun e => (e.geometry, e.lengths, e.lifetime,
    e.remaining, e.offspring)) inferInstance

def Survives {D : Type} (e : Exploration D) (t : ℝ≥0) : Prop :=
  (t : ℝ≥0∞) < e.lifetime

def lengthPast {D : Type} (t : ℝ≥0) : MeasurableSpace (Exploration D) :=
  MeasurableSpace.comap (fun e => stoppedPath e.lengths t) inferInstance

/-- Right-continuous raw length filtration. Null completion is taken relative
to the specified probability law when needed, never to embedded geometry. -/
def lengthRightPast {D : Type} (t : ℝ≥0) : MeasurableSpace (Exploration D) :=
  ⨅ u : {u : ℝ≥0 // t < u}, lengthPast u.val

def IsLengthStop {D : Type} (τ : Exploration D → ℝ≥0) : Prop :=
  ∀ t, MeasurableSet[lengthRightPast t] {e | τ e ≤ t}

def lengthStopPast {D : Type} (τ : Exploration D → ℝ≥0) :
    MeasurableSpace (Exploration D) :=
  MeasurableSpace.comap (fun e => (τ e, stoppedPath e.lengths (τ e))) inferInstance

def SelectedJump {D : Type} (e : Exploration D) (t : ℝ≥0) : Prop :=
  ∃ n c, e.offspring n = some c ∧ c.time = t

/-- Finite threshold windows retain side, sign, actual root and surface. -/
def InWindow {D : Type} (s t : ℝ≥0) (ε R : ℝ) (c : PinchDisk D) : Prop :=
  c.time ∈ Ioc s t ∧ c.perimeter ∈ Ioc ε R

def LocallyFinite {D : Type} (c : Offspring D) : Prop :=
  ∀ t ε, 0 < ε → {n | ∃ d, c n = some d ∧ d.time ≤ t ∧ ε < d.perimeter}.Finite

def positiveCount {D : Type} (c : Offspring D) (s t : ℝ≥0) (ε : ℝ) : ℝ :=
  ({n | ∃ d, c n = some d ∧ d.positive = true ∧ InWindow s t ε (2 * ε) d}.ncard : ℝ)

def recoveredClock {D : Type} (γ : ℝ) (c : Offspring D) (s t : ℝ≥0) : ℝ :=
  limUnder atTop fun n : ℕ => positiveCount c s t ((1 / 2 : ℝ) ^ n) /
    countRate γ ((1 / 2 : ℝ) ^ n)

/-- A concrete empty record witnesses that no geometric theorem was placed
in the data type. -/
def constantLengths (z : Split) : LengthPath :=
  ⟨fun _ => z, by exact continuous_const.isCadlag⟩

def emptyGeometry : Geometry := ⟨fun _ => 0, fun _ => 0, fun _ => 0,
  fun _ => 0, fun _ => 0, fun _ => 0, fun _ => none⟩

def emptyExploration (D : Type) : Exploration D :=
  ⟨emptyGeometry, constantLengths 0, 0, fun _ => none, fun _ => none⟩

example (D : Type) : (emptyExploration D).lifetime = 0 := rfl
example : jumpCoefficient 2 false = 1 / 2 := rfl
example (z : Split) : (constantLengths z).val 0 = z := rfl
example (D : Type) [MeasurableSpace D] :
    offspringMeasure (fun _ => (none : Option (PinchDisk D))) = 0 := by
  simp [offspringMeasure, MoT.pointMeasure]

end CriticalFK.S05
