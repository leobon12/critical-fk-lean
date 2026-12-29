import CriticalFK.F08Definitions
import CriticalFK.S03DefsKernels
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! Reference sampling operations for §7.4. Upstream words, disks and exact affine
fibers are arguments, not new definitions of S03/S08/S12 objects. All operations
are total; normalization and measurability are separate statement targets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace CriticalFK.S13

/-- Counting a supplied discrete mass, including occurrence multiplicities. -/
def atomicLaw {A : Type*} [MeasurableSpace A] (mass : A → ℝ≥0∞) : Measure A :=
  Measure.sum fun a => mass a • Measure.dirac a

/-- Use an explicit cemetery when the proposed mass cannot be normalized. -/
def normalizeOr {A : Type*} [MeasurableSpace A] (cemetery : A) (μ : Measure A) :
    Measure A :=
  if μ univ = 0 ∨ μ univ = ∞ then Measure.dirac cemetery else (μ univ)⁻¹ • μ

@[simp] theorem normalizeOr_zero {A : Type*} [MeasurableSpace A] (a : A) :
    normalizeOr a 0 = Measure.dirac a := by simp [normalizeOr]

/-- The *unconditioned* geometric run in a designated chunk, before a disk tilt. -/
abbrev geometricRunMass := S03.geometricMass

/-- A fixed number of independent runs; no total-inner-size conditioning. -/
def chunkMass (n : ℕ) (runs : List ℕ) : ℝ≥0∞ :=
  if runs.length = n then (runs.map geometricRunMass).prod else 0

@[simp] theorem chunkMass_empty : chunkMass 0 [] = 1 := by simp [chunkMass]

/-- An ordinary iid word using the supplied true decorated step law (5.1).
No survival or bottom-barrier indicator belongs in this mass. -/
def rawWordMass {Step : Type*} (stepMass : Step → ℝ≥0∞) (n : ℕ)
    (word : List Step) : ℝ≥0∞ :=
  if word.length = n then (word.map stepMass).prod else 0

@[simp] theorem rawWordMass_empty {Step : Type*} (p : Step → ℝ≥0∞) :
    rawWordMass p 0 [] = 1 := by simp [rawWordMass]

/-- Positive Gaussian in ambient integer coordinates. The affine fiber itself
is supplied by S12, with its exact residue class and local discrepancy shift. -/
def gaussianWeight {d : ℕ} (P σ : ℝ) (mean : Fin d → ℝ) (x : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(∑ i, ((x i : ℝ) / P - mean i) ^ 2) / (2 * σ ^ 2)))

def fiberMass {d : ℕ} (fiber : Set (Fin d → ℤ)) (P σ : ℝ)
    (mean : Fin d → ℝ) (x : Fin d → ℤ) : ℝ≥0∞ := by
  classical
  exact if x ∈ fiber then gaussianWeight P σ mean x else 0

def fiberLaw {d : ℕ} (fiber : Set (Fin d → ℤ)) (P σ : ℝ)
    (mean : Fin d → ℝ) : Measure (Fin d → ℤ) :=
  normalizeOr 0 (atomicLaw (fiberMass fiber P σ mean))

@[simp] theorem fiberMass_outside {d : ℕ} (F : Set (Fin d → ℤ)) (P σ : ℝ)
    (m : Fin d → ℝ) (x : Fin d → ℤ) (hx : x ∉ F) :
    fiberMass F P σ m x = 0 := by simp [fiberMass, hx]

/-- Explicit stages, with no unproved probability, existence or convergence field.
`A` is the counts/words/runs stage; `O` the exact projected coordinates; `D` the
retained terminal fillings. S03 and S12 supply these types and exact masses. -/
structure ReferenceRecipe (A O D : Type*) where
  firstMass : ℝ → A → ℝ≥0∞
  completionMass : ℝ → A → O → ℝ≥0∞
  terminalMass : O → D → ℝ≥0∞
  cemeteryFirst : A
  cemeteryCompletion : O
  cemeteryTerminal : D

def firstLaw {A O D : Type*} [MeasurableSpace A]
    (r : ReferenceRecipe A O D) (P : ℝ) : Measure A :=
  normalizeOr r.cemeteryFirst (atomicLaw (r.firstMass P))

def completionLaw {A O D : Type*} [MeasurableSpace O]
    (r : ReferenceRecipe A O D) (P : ℝ) (a : A) : Measure O :=
  normalizeOr r.cemeteryCompletion (atomicLaw (r.completionMass P a))

def terminalLaw {A O D : Type*} [MeasurableSpace D]
    (r : ReferenceRecipe A O D) (o : O) : Measure D :=
  normalizeOr r.cemeteryTerminal (atomicLaw (r.terminalMass o))

/-- Total kernel constructor; a missing measurability proof is not a field of
the reference experiment. D7.14 asserts that the fallback is unused. -/
def kernelOrZero {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → Measure B) : Kernel A B := by
  classical
  exact if h : Measurable f then ⟨f, h⟩ else 0

theorem kernelOrZero_apply {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → Measure B) (hf : Measurable f) (a : A) :
    kernelOrZero f a = f a := by simp [kernelOrZero, hf]

/-- Sampling order is first words/runs, then the exact local fiber, then disks.
The first stage is never reweighted by terminal size. -/
def referenceExperiment {A O D : Type*} [MeasurableSpace A] [MeasurableSpace O]
    [MeasurableSpace D] (r : ReferenceRecipe A O D) (P : ℝ) :
    Measure ((A × O) × D) :=
  (firstLaw r P ⊗ₘ kernelOrZero (completionLaw r P)) ⊗ₘ
    kernelOrZero (fun z : A × O => terminalLaw r z.2)

/-- A compiled nonempty recipe, useful to test the zero-dimensional convention. -/
def singletonRecipe : ReferenceRecipe Unit Unit Unit :=
  ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ _ => 1, (), (), ()⟩

example : singletonRecipe.firstMass 2 () = 1 := rfl

/-- Exact atomic likelihood ratio. Its identification as a density is a target,
not an assumption of this definition. The raw occurrence space must be retained. -/
def massRatio {A : Type*} (actual reference : A → ℝ≥0∞) (a : A) : ℝ≥0∞ :=
  actual a / reference a

@[simp] theorem massRatio_zero {A : Type*} (r : A → ℝ≥0∞) (a : A) :
    massRatio (fun _ => 0) r a = 0 := by simp [massRatio]

end CriticalFK.S13
