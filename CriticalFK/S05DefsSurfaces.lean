import CriticalFK.S05DefsBranch
import CriticalFK.S05DefsStable
import CriticalFK.S04DefsMarks

/-! S04's disk laws are used without a second definition. `D` is their
once-marked canonical representative. Two-mark observations include the
remaining component's target. Only conformally invariant tests enter the
conditional independence assertions. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

abbrev D := S04.RootedState
abbrev MarkedD := D × ℂ
abbrev E := Exploration D
abbrev K (γ : ℝ) := S04.sampledRootLaw γ
abbrev J (γ : ℝ) (z : Split) := S04.prescribedTargetLaw γ (total z) (z.1 / total z)

def unitField (γ : ℝ) (d : S04.DiskState) : S04.DiskField :=
  chg γ dWin (fun z => Complex.log (S04.uncayley z)) d.1

def rootSurface (γ : ℝ) (d : D) : Srf 1 :=
  ⟨dWin, unitField γ d.1, fun _ => bdryMark dWin d.2⟩

def markedSurface (γ : ℝ) (d : MarkedD) : Srf 2 :=
  ⟨dWin, unitField γ d.1.1, ![bdryMark dWin d.1.2, bdryMark dWin d.2]⟩

def DiskDataSupported (d : S04.DiskState) : Prop :=
  (d.2.1 : Measure ℂ) (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 ∧
  (d.2.2 : Measure ℂ) S04.boundaryCircleᶜ = 0

/-- The SAME conformal change transports the field, prime marks, area and
boundary measure. Including the observed measures here permits tests of the
full disk data without demanding covariance of junk field representatives. -/
def RootInvariant {V : Type} (γ : ℝ) (F : D → V) : Prop :=
  ∀ d d' (f : ℂ → ℂ), DiskDataSupported d.1 → DiskDataSupported d'.1 →
    ConfOnto f dWin dWin →
    ContinuousOn f (Metric.closedBall 0 1) →
    rootSurface γ d' = (rootSurface γ d).pull γ dWin f →
    (d.1.2.1 : Measure ℂ) = (d'.1.2.1 : Measure ℂ).map f →
    (d.1.2.2 : Measure ℂ) = (d'.1.2.2 : Measure ℂ).map f → F d = F d'

def MarkInvariant {V : Type} (γ : ℝ) (F : MarkedD → V) : Prop :=
  ∀ d d' (f : ℂ → ℂ), DiskDataSupported d.1.1 → DiskDataSupported d'.1.1 →
    ConfOnto f dWin dWin →
    ContinuousOn f (Metric.closedBall 0 1) →
    markedSurface γ d' = (markedSurface γ d).pull γ dWin f →
    (d.1.1.2.1 : Measure ℂ) = (d'.1.1.2.1 : Measure ℂ).map f →
    (d.1.1.2.2 : Measure ℂ) = (d'.1.1.2.2 : Measure ℂ).map f → F d = F d'

def postValue (e : E) (t : ℝ≥0) (F : MarkedD → ℝ≥0∞) : ℝ≥0∞ :=
  match e.remaining t with | none => 0 | some c => F (c.disk, c.target)

def childValue (e : E) (n : ℕ) (F : D → ℝ≥0∞) : ℝ≥0∞ :=
  match e.offspring n with | none => 0 | some c => F c.disk

def childKernel (γ : ℝ) (e : E) (n : ℕ) (F : D → ℝ≥0∞) : ℝ≥0∞ :=
  match e.offspring n with | none => 0 | some c => ∫⁻ d, F d ∂K γ c.perimeter

/-- All finite cylinder tests, including the empty one. Index selections and
the testing event use the stopped length past. They may not inspect payloads.
Survival is an indicator, not a normalization of either measure. -/
def Factorization (γ : ℝ) (P : Measure E) (τ : E → ℝ≥0)
    (past : MeasurableSpace E) : Prop :=
  ∀ n : ℕ, ∀ pick : E → Fin n → ℕ, Measurable[past] pick →
  (∀ e, Function.Injective (pick e)) →
  ∀ F : MarkedD → ℝ≥0∞, Measurable F → MarkInvariant γ F →
  (∀ d, F d ≤ 1) → ∀ G : Fin n → D → ℝ≥0∞,
  (∀ i, Measurable (G i)) → (∀ i, RootInvariant γ (G i)) →
  (∀ i d, G i d ≤ 1) → ∀ A : Set E, MeasurableSet[past] A →
  (∀ᵐ e ∂P, e ∈ A → Survives e (τ e) ∧
    ∀ i, ∃ c, e.offspring (pick e i) = some c ∧ c.time ≤ τ e) →
  (∫⁻ e in A, postValue e (τ e) F * ∏ i, childValue e (pick e i) (G i) ∂P) =
    ∫⁻ e in A, (∫⁻ d, F d ∂J γ (e.lengths.val (τ e))) *
      ∏ i, childKernel γ e (pick e i) (G i) ∂P

/-- Generic version, reusable without assuming that arbitrary kernels are
quantum-disk laws. The generic lemma will explicitly state its input identities. -/
def KernelFactorization {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) (past : MeasurableSpace Ω)
    (post : Ω → X) (child : ℕ → Ω → Y) (R : Ω → Measure X)
    (C : ℕ → Ω → Measure Y) : Prop :=
  ∀ n : ℕ, ∀ k : Fin n → ℕ, Function.Injective k →
  ∀ A : Set Ω, MeasurableSet[past] A →
  ∀ B : Set X, MeasurableSet B → ∀ V : Fin n → Set Y,
  (∀ i, MeasurableSet (V i)) →
  P (A ∩ {ω | post ω ∈ B ∧ ∀ i, child (k i) ω ∈ V i}) =
    ∫⁻ ω in A, R ω B * ∏ i, C (k i) ω (V i) ∂P

/-- The parent chart uses source and target and fixes the positive real point
1 at the midpoint of their counterclockwise Euclidean boundary arc. -/
def parentChart (d : MarkedD) : SphereMap :=
  if h : ∃ f : SphereMap, ChordChart f disc (pt d.1.2) (pt d.2) ∧
      f (realPt 1) = pt (S04.circleFrom d.1.2 (S04.turn d.1.2 d.2 / 2))
  then h.choose else id

def parentTrace (d : MarkedD) (g : Geometry) (s : ℝ≥0) : ℂ :=
  value (parentChart d (pt (g.full s)))

def complementAt (d : MarkedD) (g : Geometry) (s : ℝ≥0) : Set ℂ :=
  IGBlueprint.D \ (parentTrace d g '' Icc 0 s)

/-- The component with an untouched radial target collar. An arbitrary
component whose closure happens to contain the target is not sufficient. -/
def IsTargetComponent (d : MarkedD) (g : Geometry) (s : ℝ≥0) (U : Set ℂ) : Prop :=
  IsComp (complementAt d g s) U ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (max 0 (1 - ε)) 1,
    (r : ℂ) * d.2 ∈ U

def targetComponent (d : MarkedD) (g : Geometry) (s : ℝ≥0) : Set ℂ :=
  if h : ∃! U, IsTargetComponent d g s U then h.exists.choose else ∅

def IsComponentChart (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f IGBlueprint.D ∧ BijOn f IGBlueprint.D U

/-- Radial boundary value, with the ordinary `limUnder` fallback. Continuity
of the entire closure map is a conclusion of U4.5-closure. -/
def radialExtension (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then f z else if ‖z‖ = 1 then limUnder (𝓝[<] (1 : ℝ)) fun r : ℝ => f ((r : ℂ) * z) else 0

def pulledDisk (γ : ℝ) (parent : S04.DiskState) (f : ℂ → ℂ) : S04.DiskState :=
  S04.diskState γ (chg γ quantumStrip (f ∘ S04.compactify) (unitField γ parent))

def sidePrime (c : Component D) (i : Bool) (q : ℝ) : ℂ :=
  S04.boundaryLabel c.disk.1.2.2 c.target
    ((if i then q else -q) / (c.disk.1.2.2 univ).toReal)

/-- This is a definition of the geometric/field readout, not a disk-law
assumption. Root access is determined by approaching the stopped trace from
the interior, rather than by choosing an arbitrary preimage of its image. -/
def ComponentReadout (γ : ℝ) (d : MarkedD) (g : Geometry)
    (s : ℝ≥0) (c : Component D) : Prop :=
  IsComponentChart (targetComponent d g s) c.chart ∧
  c.chart = radialExtension c.chart ∧ c.disk.1 = pulledDisk γ d.1.1 c.chart ∧
  c.source = c.disk.2 ∧ c.chart c.target = d.2 ∧
  c.chart c.source = parentTrace d g s ∧
  c.source ∈ S04.boundaryCircle ∧ c.target ∈ S04.boundaryCircle ∧
  c.source ≠ c.target ∧ ∀ i q, c.prime i q = sidePrime c i q

def CutReadout (γ : ℝ) (d : MarkedD) (g : Geometry)
    (birth : ℝ≥0) (c : PinchDisk D) : Prop :=
  (∃ U, IsComp (complementAt d g birth) U ∧
    U ≠ targetComponent d g birth ∧ IsComponentChart U c.chart ∧
    ∀ s < birth, ¬ IsComp (complementAt d g s) U) ∧
  c.chart = radialExtension c.chart ∧ c.disk.1 = pulledDisk γ d.1.1 c.chart ∧
  c.root = parentTrace d g birth ∧ c.chart c.disk.2 = c.root ∧
  c.disk.2 ∈ S04.boundaryCircle ∧
  c.perimeter = (c.disk.1.2.2 univ).toReal ∧
  ∀ q, c.prime q = S04.boundaryLabel c.disk.1.2.2 c.disk.2
    ((if c.side then q else -q) / c.perimeter)

example (γ : ℝ) (d : D) : (rootSurface γ d).mark 0 = bdryMark dWin d.2 := rfl
example (e : E) (t : ℝ≥0) (h : e.remaining t = none) :
    postValue e t (fun _ => 1) = 0 := by simp [postValue, h]
example (γ : ℝ) (z : Split) :
    J γ z = S04.prescribedTargetLaw γ (z.1 + z.2) (z.1 / (z.1 + z.2)) := rfl

end CriticalFK.S05
