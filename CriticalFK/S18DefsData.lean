import CriticalFK.S18DefsComparison
import CriticalFK.S18DefsModification

/-! Data-only argument records for the model-facing statement schemas.
These aggregate existing owner objects; they neither define a new extraction
nor assume any assertion of §§9.4–9.6. The missing actual joint extraction law
is an explicit argument, never an opaque `ValidModel` proposition. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S18

structure ComparisonInput (Ω : Type) [MeasurableSpace Ω] (O : Window)
    (W : ℕ → Type) where
  laws : ℤ → Set (Measure Ω)
  passage : ℤ → S17.PassageData Ω O W
  metric : ℤ → Ω → P02.Distance O
  ξ : ℝ

def ComparisonInput.C {Ω O W} [MeasurableSpace Ω]
    (x : ComparisonInput Ω O W) (r : ℤ) : ℝ≥0∞ :=
  upperFactor (x.laws r) (x.passage r) (x.metric r)

def ComparisonInput.c {Ω O W} [MeasurableSpace Ω]
    (x : ComparisonInput Ω O W) (r : ℤ) : ℝ≥0∞ :=
  lowerFactor (x.laws r) (x.passage r) (x.metric r)

/-- The all-offset conclusion has one scalar and a separate full-measure event
for each input law; countable offsets can subsequently share one null set. -/
def ComparisonInput.Rigid {Ω O W} [MeasurableSpace Ω]
    (x : ComparisonInput Ω O W) (a : ℝ≥0) : Prop :=
  ∀ r : ℤ, RigidAt (x.laws r) (x.passage r) (x.metric r) a

theorem ComparisonInput.rigid_zero_offset {Ω O W} [MeasurableSpace Ω]
    (x : ComparisonInput Ω O W) (a : ℝ≥0) (h : x.Rigid a) : x.c 0 = x.C 0 :=
  rigidAt_factors _ _ _ _ (h 0)

/-- Data for one local model. I and X are the owners' retained inner payload
and COMPLETE exterior vector, with their supplied sigma algebras. -/
structure ModificationInput (Ω I X : Type) [MeasurableSpace Ω]
    (O : Window) (W : ℕ → Type) where
  law : Measure Ω
  passage : S17.PassageData Ω O W
  field : Ω → Fld O
  metric : Ω → P02.Distance O
  geometry : S15.ShellGeometry
  successful : S15.Shell → Set Ω
  inner : S15.Shell → Ω → I
  exterior : S15.Shell → Ω → X
  ξ : ℝ
  C : ℝ
  c₁ : ℝ

/-- Raw data for the fixed safe witness. Its inequalities and positive mass
are conclusions, not fields. U,W are subsets of the ordinary owner window O. -/
structure Witness (O : Window) where
  U : Set O
  W : Set O
  K : Set O
  p₀ : O
  p₁ : O
  A : ℝ
  A₁ : ℝ
  s₀ : ℝ

def Witness.length {O : Window} (v : Witness O) (d : P02.Distance O) : ℝ≥0∞ :=
  P02.internalDistance d v.W v.p₀ v.p₁

def Witness.exit {O : Window} (v : Witness O) (d : P02.Distance O)
    (p : O) : ℝ≥0∞ := ⨅ q ∈ v.W \ v.K, P02.internalDistance d v.W p q

def Witness.event {Ω O W} (v : Witness O) (E : S17.PassageData Ω O W)
    (d : Ω → P02.Distance O) (C η : ℝ) : Set Ω :=
  {ω | ENNReal.ofReal v.A < v.length (d ω) ∧
    v.length (d ω) < ENNReal.ofReal v.A₁ ∧
    ENNReal.ofReal v.s₀ * v.length (d ω) < v.exit (d ω) v.p₀ ∧
    ENNReal.ofReal v.s₀ * v.length (d ω) < v.exit (d ω) v.p₁ ∧
    ENNReal.ofReal (C - η) * v.length (d ω) < S17.F_U E ω v.U v.p₀ v.p₁}

def Witness.Safe {O : Window} (v : Witness O) : Prop :=
  IsOpen v.U ∧ IsOpen v.W ∧ IsCompact (closure v.U) ∧ closure v.U ⊆ v.W ∧
  IsCompact v.K ∧ v.K ⊆ v.U ∧ v.p₀ ∈ v.K ∧ v.p₁ ∈ v.K ∧ v.p₀ ≠ v.p₁ ∧
  0 < v.A ∧ v.A < v.A₁ ∧ v.A₁ ≤ 2 * v.A ∧ 1 < v.s₀

theorem Witness.event_positive_length {Ω O W} (v : Witness O)
    (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O) (C η : ℝ)
    (ω : Ω) (h : ω ∈ v.event E d C η) : 0 < v.length (d ω) :=
  lt_of_le_of_lt bot_le h.1

/-- Finite counts are explicit functions of the sample. Entry identifiers
include the deterministic geometry and recipe index; no normalized hit law. -/
structure VisitInput (Ω : Type) [MeasurableSpace Ω] where
  inputLaw : Measure Ω
  outputLaw : Measure Ω
  event : Set Ω
  relaxed : ℕ → Set Ω
  entries : ℕ → Finset ℕ
  label : ℕ → ℕ → ℤ
  hit : ℕ → ℕ → Set Ω
  eligible : ℕ → ℕ → Set Ω
  ξ : ℝ
  A : ℝ
  η : ℝ

def VisitInput.inputWeight {Ω} [MeasurableSpace Ω] (v : VisitInput Ω)
    (N : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ e ∈ v.entries N, (v.event ∩ v.hit N e).indicator
    (fun _ => ENNReal.ofReal (weight v.ξ (v.label N e))) ω

def VisitInput.outputWeight {Ω} [MeasurableSpace Ω] (v : VisitInput Ω)
    (N : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ e ∈ v.entries N, (v.eligible N e).indicator
    (fun _ => ENNReal.ofReal (weight v.ξ (v.label N e))) ω

theorem VisitInput.inputWeight_empty {Ω} [MeasurableSpace Ω]
    (v : VisitInput Ω) (N : ℕ) (ω : Ω) (h : v.entries N = ∅) :
    v.inputWeight N ω = 0 := by simp [VisitInput.inputWeight, h]

theorem Witness.exit_empty {O : Window} (v : Witness O) (d : P02.Distance O)
    (p : O) (h : v.W \ v.K = ∅) : v.exit d p = ∞ := by
  simp [Witness.exit, h]

end CriticalFK.S18
