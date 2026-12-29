import CriticalFK.S04Defs
import LQGMetric.Field.RandomDist
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Total measurable-limit choices. Existence is never a structure field.
`probabilityLimit` selects a measurable local limit if one exists; otherwise
it is identically zero. Its defining specification says only convergence
and local finiteness, not moments, covariance, positivity, or diffuseness.
It is right only almost surely for each law: never read it along an uncountable
family of fields. The critical boundary measure does not use it.
This prevents turning those theorems into assumptions on a disk object. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- Real convergence in probability, with the sample sigma algebra explicit. -/
def InProbability {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (l : Filter T) (X : T → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun t => P {ω | ε < |X t ω - Y ω|}) l (𝓝 0)

def LocalFiniteOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (D : Set E) (μ : Measure E) : Prop :=
  μ Dᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ D → μ K < ⊤

/-- Local weak convergence in probability; every compactly supported test
is used, with its support contained in the observation patch. -/
def LocalMeasureProbability {Ω T E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] (P : Measure Ω) (D : Set E)
    (l : Filter T) (X : T → Ω → Measure E) (Y : Ω → Measure E) : Prop :=
  ∀ f : E → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D →
    InProbability P l (fun t ω => ∫ x, f x ∂X t ω) (fun ω => ∫ x, f x ∂Y ω)

def MeasureProbability {Ω T E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] (P : Measure Ω)
    (l : Filter T) (X : T → Ω → Measure E) (Y : Ω → Measure E) : Prop :=
  ∀ f : BoundedContinuousFunction E ℝ, InProbability P l
    (fun t ω => ∫ x, f x ∂X t ω) (fun ω => ∫ x, f x ∂Y ω)

/-- A measurable local parameter-limit version on a specified class of laws. -/
def LimitSpec {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    [TopologicalSpace E] (D : Set E) (laws : Measure F → Prop)
    (M : ℝ → F → Measure E) (N : F → Measure E) : Prop :=
  Measurable N ∧ ∀ P, IsProbabilityMeasure P → laws P →
    (∀ᵐ h ∂P, LocalFiniteOn D (N h)) ∧
    LocalMeasureProbability P D (𝓝[<] (2 : ℝ)) M N

/-- Guarded existence, with a fixed zero fallback. -/
def probabilityLimit {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    [TopologicalSpace E] (D : Set E) (laws : Measure F → Prop)
    (M : ℝ → F → Measure E) : F → Measure E :=
  if h : ∃ N, LimitSpec D laws M N then h.choose else fun _ => 0

/-- Boundary chaos in the initial units, on one actual flat edge. -/
def boundaryBelow (γ : ℝ) {U : Window} (I : Set ℝ) (h : Fld U) : Measure ℝ :=
  (ENNReal.ofReal (gap γ))⁻¹ • edgeLen γ I h

/-- Vague limit on the edge `I`, along one deterministic sequence of parameters. -/
def BoundarySequenceLimit {U : Window} (I : Set ℝ) (a : ℕ → ℝ) (h : Fld U)
    (μ : Measure ℝ) : Prop :=
  QuantumZipper.IsVagueLimitOnR I (fun n => boundaryBelow (a n) I h) μ

/-- One deterministic subsequence, selected under the fixed reference (the even
part of the whole-plane field, on the upper half-plane with its whole edge). -/
def BoundaryReferenceSubsequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ ∀ᵐ h ∂CriticalFK.S01.wholePlaneLaw, ∃ μ,
    BoundarySequenceLimit univ (fun n => CriticalFK.S01.nearParameter (a n))
      (S03F1.evenFld hWin h) μ

def boundarySubsequence : ℕ → ℕ :=
  if h : ∃ a, BoundaryReferenceSubsequence a then h.choose else id

/-- Critical boundary chaos, in initial units: the vague limit along that ONE
sequence, the same function of the field for all windows, edges and laws, as for
`S01.criticalChaos`; zero where the limit does not exist. It is canonical (a vague
limit is unique), so it may be read along uncountable families of charts. An
arbitrary version for each window and edge, as in the first draft, may not. That it is the limit in probability for
every law of the edge class is U4.2-local-chaos, not part of the definition. -/
def boundaryCritical (U : Window) (I : Set ℝ) (h : Fld U) : Measure ℝ :=
  if H : ∃ μ, BoundarySequenceLimit I
      (fun n => CriticalFK.S01.nearParameter (boundarySubsequence n)) h μ
  then H.choose else 0

def boundaryInitial (γ : ℝ) {U : Window} (I : Set ℝ) (h : Fld U) : Measure ℝ :=
  if γ = 2 then boundaryCritical U I h else boundaryBelow γ I h

/-- Specialization of the sole S01-owned critical area definition. -/
abbrev stripAreaCritical : StripField → Measure ℂ := CriticalFK.S01.criticalChaos (U := quantumStrip)

def stripArea (γ : ℝ) (h : StripField) : Measure ℂ :=
  if γ = 2 then stripAreaCritical h else stripAreaBelow γ h

/-- A half-plane representative reads both boundary occurrences separately. -/
def stripBoundaryCritical (h : StripField) : Measure ℂ :=
  (boundaryCritical hWin {0}ᶜ (chg 2 hWin Complex.log h)).map stripBoundary

def stripLengthInitial (γ : ℝ) (h : StripField) : Measure ℂ :=
  if γ = 2 then stripBoundaryCritical h else stripBoundaryBelow γ h

def stripLength (γ : ℝ) (h : StripField) : Measure ℂ :=
  ENNReal.ofReal (boundaryScale γ) • stripLengthInitial γ h

/-- A finite-measure observation is total. Statements separately ensure that
the fallback is unused on the laws in question. -/
def finiteVersion {E : Type*} [MeasurableSpace E] (μ : Measure E) : FiniteMeasure E :=
  if h : IsFiniteMeasure μ then ⟨μ, h⟩ else 0

/-- Weak distributions × finite weak area × finite weak boundary measure.
The two measures live on the same closed-disk compactification, in ℂ. -/
abbrev DiskState := StripField × FiniteMeasure ℂ × FiniteMeasure ℂ

instance stripFieldTopology : TopologicalSpace StripField := LQGMetric.weakStarTop quantumStrip

def diskState (γ : ℝ) (h : StripField) : DiskState :=
  (h, finiteVersion ((stripArea γ h).map compactify),
    finiteVersion ((stripLength γ h).map compactify))

def shapePerimeter (γ : ℝ) (ω : StripNoise) : ℝ≥0∞ :=
  stripLengthInitial γ (stripShape γ ω) univ

def shapeArea (γ : ℝ) (ω : StripNoise) : ℝ≥0∞ := stripArea γ (stripShape γ ω) univ

/-- At criticality the tilt is absent. At γ<2 it is the normalized power tilt. -/
def shapeLaw (γ : ℝ) : Measure StripNoise := if γ = 2 then stripNoiseLaw else diskTilt γ

def diskField (γ s : ℝ) (ω : StripNoise) : StripField :=
  shift (stripShape γ ω)
    (perimeterShift γ (s / boundaryScale γ) (shapePerimeter γ ω))

def diskLaw (γ s : ℝ) : Measure DiskState :=
  (shapeLaw γ).map (fun ω => diskState γ (diskField γ s ω))

def criticalDisk (s : ℝ) : Measure DiskState := diskLaw 2 s

/-- Same critical disk as a field in the unit disk. -/
def criticalDiskUnitChart (s : ℝ) : Measure DiskField :=
  (stripNoiseLaw.map (diskField 2 s)).map
    (chg 2 dWin (fun z => Complex.log (uncayley z)))

/-- Weak convergence of laws, with measurability/probability stated separately. -/
def WeakLaw {T E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (l : Filter T) (P : T → Measure E) (Q : Measure E) : Prop :=
  ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun t => ∫ x, f x ∂P t) l (𝓝 (∫ x, f x ∂Q))

theorem probabilityLimit_spec {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    [TopologicalSpace E] {D : Set E} {laws : Measure F → Prop}
    {M : ℝ → F → Measure E} (h : ∃ N, LimitSpec D laws M N) :
    LimitSpec D laws M (probabilityLimit D laws M) := by
  simp only [probabilityLimit, dite_eq_left h]
  exact h.choose_spec

example : (finiteVersion (0 : Measure ℂ) : Measure ℂ) = 0 := by
  have e : finiteVersion (0 : Measure ℂ) = 0 := by
    unfold finiteVersion
    exact dite_eq_left (by infer_instance)
  rw [e]
  rfl
example (h : StripField) : stripArea 2 h = stripAreaCritical h := by simp [stripArea]
example (h : StripField) : stripLengthInitial 2 h = stripBoundaryCritical h := by
  simp [stripLengthInitial]
example : shapeLaw 2 = stripNoiseLaw := by simp [shapeLaw]

end CriticalFK.S04
