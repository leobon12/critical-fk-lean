import CriticalFK.P597Units
import CriticalFK.I01StatementsActualSpatial
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Interfaces separating the finite likelihood, its limit, and kernel versions. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P597
open I01

abbrev Pair := BlockParameter × BlockPayload

/-- All data of one comparison; the assertions are in `Valid`. -/
structure ReferenceProblem where
  P : ℕ → ℝ
  P' : ℕ → ℝ
  r : ℝ
  F : LocalReaders
  c : FiniteChartCode
  b : Fin c.blocks
  old : Measure Pair
  new : Measure Pair

def ReferenceProblem.Valid (d : ReferenceProblem) : Prop :=
  0 < d.r ∧ Tendsto d.P atTop atTop ∧ Tendsto d.P' atTop atTop ∧
  Tendsto (fun j => d.P' j / d.P j) atTop (𝓝 d.r) ∧ d.F.Borel ∧ d.c.Separable ∧
  S03.WeakLimit (fun j => referencePairLaw d.c d.b (d.P j) (d.F j d.c d.b)) d.old ∧
  S03.WeakLimit (fun j => referencePairLaw d.c d.b (d.P' j) (d.F j d.c d.b)) d.new

/-- The atomic likelihood retains the chunk discrepancy and the Gaussian normalizer.
It is not asserted to factor through `BlockParameter` at finite size. -/
def rawLikelihood (c : FiniteChartCode) (b : Fin c.blocks) (P P' : ℝ)
    (a : BlockAtom c b) : ℝ :=
  (referenceBlockLaw c b P' {a} / referenceBlockLaw c b P {a}).toReal

def ReferenceProblem.lift (d : ReferenceProblem) (j : ℕ) : Measure (Pair × ℝ) :=
  (augmentedReferenceLaw d.c d.b (d.P j)).map fun z =>
    ((blockParameter z.1 (d.P j),blockPayload z.1 z.2 (d.P j) (d.F j d.c d.b)),
      rawLikelihood d.c d.b (d.P j) (d.P' j) z.1)

/-- New raw law, still expressed in the OLD units. -/
def ReferenceProblem.reunit (d : ReferenceProblem) (j : ℕ) : Measure Pair :=
  (augmentedReferenceLaw d.c d.b (d.P' j)).map fun z =>
    (blockParameter z.1 (d.P j),blockPayload z.1 z.2 (d.P j) (d.F j d.c d.b))

def weightProjection (μ : Measure (Pair × ℝ)) : Measure Pair :=
  (μ.withDensity fun z => ENNReal.ofReal z.2).map Prod.fst

/-- Uniform integrability with respect to the varying lifted laws, ignoring finitely
many initial sizes. This controls mass escape, not just bounded-window densities. -/
def TailControl (μ : ℕ → Measure (Pair × ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    (∫⁻ z in {z : Pair × ℝ | C < z.2}, ENNReal.ofReal z.2 ∂μ j) ≤ ENNReal.ofReal ε

def ProfileRep (κ : SurfaceKind) {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    [IsFiniteMeasure x.primary.law]
    (T : CostUnits) (L : BlockLimits Ω) (g : ReadChart) (K : Set ℂ)
    (Q : Kernel LocalSignature SurfaceProfiles) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ b, ∀ᵐ z ∂allChartMeasure x.primary c,
    BlockProtects g x c b K z →
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x z.1) = Q (localSignature g x L c b z)

/-- A finite measure with exactly the null sets of all protecting signatures of the
charts in the scope of L7.20 (for exact sizes: charts with a reservoir only).
The second clause is the corresponding transfer rule for versions of kernels. -/
def SignatureControl (κ : SurfaceKind) {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    [IsFiniteMeasure x.primary.law]
    (T : CostUnits) (L : BlockLimits Ω) (g : ReadChart) (K : Set ℂ)
    (μ : Measure LocalSignature) : Prop :=
  (∀ E : Set LocalSignature, MeasurableSet E →
    (μ E = 0 ↔ ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ b,
      ∀ᵐ z ∂allChartMeasure x.primary c,
        BlockProtects g x c b K z → localSignature g x L c b z ∉ E)) ∧
  ∀ Q Q' : Kernel LocalSignature SurfaceProfiles,
    IsMarkovKernel Q → IsMarkovKernel Q' → (∀ᵐ σ ∂μ, Q σ = Q' σ) →
    ProfileRep κ x T L g K Q → ProfileRep κ x T L g K Q'

/-- The two versions agree where both signature measures have positive density.
No equality at unsupported values is assumed. -/
def OverlapCompatible (μ ν : Measure LocalSignature)
    (e : LocalSignature ≃ᵐ LocalSignature) (Q Q' : Kernel LocalSignature SurfaceProfiles) : Prop :=
  let ν₀ := ν.map e.symm
  ∀ᵐ σ ∂μ + ν₀,
    μ.rnDeriv (μ + ν₀) σ = 0 ∨ ν₀.rnDeriv (μ + ν₀) σ = 0 ∨ Q σ = Q' (e σ)

end CriticalFK.P597
