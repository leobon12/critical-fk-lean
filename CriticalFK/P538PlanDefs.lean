import CriticalFK.P538ELMeasurable
import CriticalFK.P538RawStages
import CriticalFK.P538MosaicAssembly
import CriticalFK.P538Primary
import CriticalFK.I01StatementsMosaics
import CriticalFK.I01StatementsRawFlows
import CriticalFK.S09StatementsMass
import CriticalFK.S09StatementsExactVolume
import CriticalFK.S12StatementsMosaics
import CriticalFK.S08StatementsRoutes
import CriticalFK.I01StatementsPrimary
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Interfaces for finite couplings, their extensions, and weak-limit lifting.
The limiting input and the neutral kernel are retained explicitly. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P538
open I01

abbrev ELArray := ℕ → ℕ → ℝ≥0∞

def arrayRead {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (unit : ℕ → ℝ) (ω : Ω) : ELArray := fun j c =>
  (rawVariationalArray x ω).value j c.unpair.1 c.unpair.2 /
    ENNReal.ofReal (unit j)

def arrayLaw {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (unit : ℕ → ℝ) : Measure ELArray := x.primary.law.map (arrayRead x unit)

theorem arrayRead_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x) (unit : ℕ → ℝ) :
    Measurable (arrayRead x unit) :=
  Measurable.of_eval fun j => Measurable.of_eval fun c =>
    (rawEL_measurable x hx.2.1 j c.unpair.1 c.unpair.2).div_const _

def restrictArray (s : ℕ → ℕ) (v : ELArray) : ELArray := fun j => v (s j)

theorem restrictArray_measurable (s : ℕ → ℕ) : Measurable (restrictArray s) :=
  Measurable.of_eval fun j => measurable_pi_apply (s j)

def ArrayConverges (v : ELArray) : Prop :=
  ∀ c, ∃ l, Tendsto (fun j => v j c) atTop (𝓝 l)

theorem arrayConverges_measurableSet : MeasurableSet {v : ELArray | ArrayConverges v} := by
  simp only [ArrayConverges, Set.ofPred_forall]
  exact MeasurableSet.iInter fun c => measurableSet_exists_tendsto
    (fun j => (measurable_pi_apply c).comp (measurable_pi_apply j))

theorem ArrayConverges.restrict {v : ELArray} (hv : ArrayConverges v)
    {s : ℕ → ℕ} (hs : StrictMono s) : ArrayConverges (restrictArray s v) := by
  intro c
  obtain ⟨l, hl⟩ := hv c
  exact ⟨l, hl.comp hs.tendsto_atTop⟩

theorem rawELLimits_of_array {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x) (unit : ℕ → ℝ)
    (h : ∀ᵐ v ∂arrayLaw x unit, ArrayConverges v) : HasRawELLimits x unit := by
  refine ⟨rawEL_measurable x hx.2.1, ?_⟩
  have ha := ae_of_ae_map (arrayRead_measurable x hx unit).aemeasurable h
  filter_upwards [ha] with ω hω
  intro q k
  obtain ⟨l, hl⟩ := hω (Nat.pair q k)
  simp only [arrayRead, Nat.unpair_pair] at hl
  rw [hl.liminf_eq]
  exact hl

/-- A continuous coordinate on the compact interval [0,infinity]. -/
def compactValue (v : ℝ≥0∞) : ℝ := ((v + 1)⁻¹).toReal

def errorBound (j : ℕ) : ℝ := (1 / 2 : ℝ)^j

/-- Only adjacent rows and the first j+1 columns are compared. -/
def badIncrement (j : ℕ) : Set ELArray :=
  {v | ∃ c ≤ j, errorBound j <
    |compactValue (v (j+1) c) - compactValue (v j c)|}

def PrefixBounds (μ : Measure ELArray) (N : ℕ) : Prop :=
  ∀ j < N, μ (badIncrement j) ≤ ENNReal.ofReal (errorBound j)

def NeutralKernelFor {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (q : Kernel S12.PrimaryInput EmbeddedPart) : Prop :=
  IsMarkovKernel q ∧
    x.primary.law.map (fun ω => (neutralPast x ω, embeddedPart x ω)) =
      (x.primary.law.map (neutralPast x)) ⊗ₘ q.comap Prod.fst measurable_fst

/-- Stronger than the requested finite-stage law: retain also T and cell places. -/
def SameAugmentedStages {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (r : ℕ → ℕ) : Prop :=
  SameRawStages x y r ∧ ∀ j,
    y.primary.law.map (fun ω => (surfaceInput y ω, rawStage y j ω)) =
      x.primary.law.map (fun ω => (surfaceInput x ω, rawStage x (r j) ω))

/-- No convergence is required by this predicate. -/
def Realizes {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (unit : ℕ → ℝ) (q : Kernel S12.PrimaryInput EmbeddedPart)
    (r : ℕ → ℕ) (μ : Measure ELArray) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω'),
    IsRawChartExtraction y ∧ SameAugmentedStages x y r ∧
      NeutralKernelFor y q ∧ arrayLaw y (unit ∘ r) = μ

abbrev PrefixSpace (N : ℕ) := SurfaceInput × (Fin (N+2) → RawStage)

def prefixPast (N : ℕ) (z : PrefixSpace N) :
    S12.PrimaryInput × (Fin (N+2) → I01.UnmarkedSample) :=
  (z.1.1, fun j => I01.forgetMarks (z.2 j).1)

def FiniteCoupling {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (q : Kernel S12.PrimaryInput EmbeddedPart) (r : ℕ → ℕ) (N : ℕ)
    (Q : Measure (PrefixSpace N)) : Prop :=
  IsProbabilityMeasure Q ∧
  (∀ j : Fin (N+2), Q.map (fun z => (z.1, z.2 j)) =
    x.primary.law.map (fun ω => (surfaceInput x ω, rawStage x (r j) ω))) ∧
  Q.map (fun z => (prefixPast N z, z.1.2)) =
    (Q.map (prefixPast N)) ⊗ₘ q.comap Prod.fst measurable_fst

def stageValue (unit : ℝ) (z : RawStage) (c : ℕ) : ℝ≥0∞ :=
  bufferedELReader c.unpair.1 c.unpair.2 z.2.1.2 / ENNReal.ofReal unit

def prefixRead (N : ℕ) (unit : ℕ → ℝ) (r : ℕ → ℕ)
    (z : PrefixSpace N) : ELArray := fun j c =>
  if h : j < N+2 then stageValue (unit (r j)) (z.2 ⟨j, h⟩) c else 0

def FiniteBounds (N : ℕ) (unit : ℕ → ℝ) (r : ℕ → ℕ)
    (Q : Measure (PrefixSpace N)) : Prop :=
  PrefixBounds (Q.map (prefixRead N unit r)) N

end CriticalFK.P538
