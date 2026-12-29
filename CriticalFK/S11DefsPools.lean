import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! S11: source pools, pp. 101–102. This is an arbitrary finite-measure
construction; it does not assume any level-line, wall, or GMC theorem. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.S11

variable {E : Type*} [MeasurableSpace E]

/-- Total normalization. Its probability property requires positive finite mass. -/
def lengthSampling (ν : Measure E) : Measure E := (ν univ)⁻¹ • ν

/-- Unused zero/infinite-mass seeds have a specified dummy value. They must
never be selected by a valid category selector. -/
def seedLaw (e₀ : E) (ν : Measure E) : Measure E :=
  if 0 < ν univ ∧ ν univ < ⊤ then lengthSampling ν else Measure.dirac e₀

/-- Slots are assigned to unrouted callers before sources are sampled.
`copy` and `caller` are countable. A common slot retains its side/occurrence
identity even when two physical arcs touch. -/
structure SourceLayout (E : Type*) [MeasurableSpace E] where
  boundary : ℕ → ℕ → Measure E
  slots : ℕ → ℕ → Finset ℕ
  category : ℕ → Set E
  common : ℕ → Measure E

def SourceLayout.covered (L : SourceLayout E) (s c : ℕ) : Set E :=
  ⋃ k ∈ L.slots s c, L.category k

def SourceLayout.privateMeasure (L : SourceLayout E) (s c : ℕ) : Measure E :=
  (L.boundary s c).restrict (L.covered s c)ᶜ

/-- These are the hypotheses of the GENERAL mixture construction, not
assumed facts about the paper's random geometry. Their geometric verification
is a separate S11 statement. -/
def SourceLayout.Valid (L : SourceLayout E) : Prop :=
  (∀ s c, 0 < L.boundary s c univ ∧ L.boundary s c univ < ⊤) ∧
  (∀ k, MeasurableSet (L.category k)) ∧
  (∀ s c k, k ∈ L.slots s c →
    L.common k = (L.boundary s c).restrict (L.category k)) ∧
  (∀ s c i, i ∈ L.slots s c → ∀ j, j ∈ L.slots s c → i ≠ j →
    Disjoint (L.category i) (L.category j)) ∧
  (∀ s c d, c ≠ d → Disjoint (L.slots s c) (L.slots s d))

def categoryLaw (L : SourceLayout E) (s c : ℕ) : Measure ℕ :=
  (∑ k ∈ L.slots s c, (L.common k univ / L.boundary s c univ) •
    Measure.dirac (k + 1)) +
  (L.privateMeasure s c univ / L.boundary s c univ) • Measure.dirac 0

abbrev SourceSeeds (E : Type*) :=
  (ℕ → E) × (ℕ → ℕ → ℕ) × (ℕ → ℕ → E)

/-- Common slot samples, all category selectors, and all private samples are
three independent product arrays. `infinitePi` itself has a zero fallback. -/
def sourceSeedLaw (e₀ : E) (L : SourceLayout E) : Measure (SourceSeeds E) :=
  (Measure.infinitePi (fun k => seedLaw e₀ (L.common k))).prod
    ((Measure.infinitePi (fun s => Measure.infinitePi (categoryLaw L s))).prod
      (Measure.infinitePi (fun s => Measure.infinitePi
        (fun c => seedLaw e₀ (L.privateMeasure s c)))))

def sourceAt (ω : SourceSeeds E) (s c : ℕ) : E :=
  match ω.2.1 s c with | k + 1 => ω.1 k | 0 => ω.2.2 s c

def sourceCoupling (e₀ : E) (L : SourceLayout E) : Measure (ℕ → ℕ → E) :=
  (sourceSeedLaw e₀ L).map sourceAt

def densePoolLaw (e₀ : E) (ν : Measure E) : Measure (ℕ → E) :=
  Measure.infinitePi (fun _ : ℕ => seedLaw e₀ ν)

/-- Additional target pools are independent of ALL source seeds. -/
def sourcesAndPoolsLaw (e₀ : E) (L : SourceLayout E)
    (arcs : ℕ → Measure E) : Measure (SourceSeeds E × (ℕ → ℕ → E)) :=
  (sourceSeedLaw e₀ L).prod (Measure.infinitePi (densePoolLaw e₀ ∘ arcs))

/-- Mixture on an arbitrary Borel test: use restricted measures before
normalizing, so zero categories cannot create a division convention error. -/
def mixtureLaw (L : SourceLayout E) (s c : ℕ) : Measure E :=
  (L.boundary s c univ)⁻¹ •
    ((∑ k ∈ L.slots s c, L.common k) + L.privateMeasure s c)

example (e₀ : E) : seedLaw e₀ (0 : Measure E) = Measure.dirac e₀ := by
  simp [seedLaw]
example : lengthSampling (0 : Measure E) = 0 := by simp [lengthSampling]
example (ω : SourceSeeds E) (s c k : ℕ) (h : ω.2.1 s c = k + 1) :
    sourceAt ω s c = ω.1 k := by simp [sourceAt, h]
example (ω : SourceSeeds E) (s c : ℕ) (h : ω.2.1 s c = 0) :
    sourceAt ω s c = ω.2.2 s c := by simp [sourceAt, h]

end CriticalFK.S11
