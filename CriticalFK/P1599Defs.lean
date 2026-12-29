import CriticalFK.I01DefsSharedInput
import CriticalFK.P557Record
import CriticalFK.P599Family

/-! P1599: definitions for `P557.Gap1` (`P557.CouplingFamily`). A law of one whole stage together with the embedded input
is fixed for every size; all extractions live over one law of the input. The first definitions are now in
`I01DefsSharedInput`; here are only their old names. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1599
open I01 P557

export I01 (FullStage stageRead inputLaw wholeSizes)

def chartOf (q : FullStage) : ChartStage := q.1.2.1.1

/-- Old name of `I01.IsClosedExtraction`. -/
abbrev Good (Λ : Measure SurfaceInput) {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) : Prop :=
  IsClosedExtraction Λ y

/-- Old name of `I01.StageSupply`. -/
abbrev Supply (Λ : Measure SurfaceInput) (J : ℝ → Measure FullStage) (A : Set ℝ) : Prop := StageSupply Λ J A

/-- Small crossing lengths are unlikely, uniformly for sizes in compact sets. -/
def LengthsBelow (J : ℝ → Measure FullStage) : Prop :=
  ∀ η M : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ P ∈ Icc 1 M,
    (J P).map chartOf {s | stageEL s ≤ ENNReal.ofReal c} ≤ ENNReal.ofReal η

/-! The pieces. -/

/-- The stages of x on a standard Borel space. -/
def StandardCopy : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    ∀ (k : ℕ → ℕ) (N : ℕ), StrictMono k →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ (∀ j < N, r j = j) ∧ Good (inputLaw x) y ∧ y.primary.scale = x.primary.scale ∘ k ∘ r ∧
      ∀ j, y.primary.law.map (chartStage y j) = x.primary.law.map (chartStage x (k (r j)))

/-- One stage law for each whole size over one input law, whose chart `sphere` is an ordinary frame
on the event "third mark red" (K35), whose marks are free (K43), with the exact law of sphere and central loop (K44): the clauses of
`I01.IsSharedInput`. -/
def WholeSupply : Prop :=
  ∃ (Λ : Measure SurfaceInput) (J : ℝ → Measure FullStage), Supply Λ J wholeSizes ∧ EvenRed Λ ∧ FreeMarks Λ ∧ P1816.MixedPair Λ

def AllSizes : Prop :=
  ∀ (Λ : Measure SurfaceInput) (J : ℝ → Measure FullStage), Supply Λ J wholeSizes →
    ∃ J' : ℝ → Measure FullStage, Supply Λ J' univ ∧ LengthsBelow J'

/-- The first N stages of an extraction may be replaced by given stages of other extractions. -/
def PrefixChange : Prop :=
  ∀ (Λ : Measure SurfaceInput) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω),
    Good Λ y → ∀ (N : ℕ) (W : ℕ → Type) [∀ i, MeasurableSpace (W i)] [∀ i, StandardBorelSpace (W i)]
      (w : ∀ i, RawSurfaceData (W i)) (k : ℕ → ℕ), (∀ i, IsRawChartExtraction (w i)) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (z : RawSurfaceData Ω'), Good Λ z ∧
      (∀ j < N, z.primary.scale j = (w j).primary.scale (k j) ∧
        z.primary.law.map (chartStage z j) = (w j).primary.law.map (chartStage (w j) (k j))) ∧
      ∀ j, N ≤ j → z.primary.scale j = y.primary.scale j ∧
        z.primary.law.map (chartStage z j) = y.primary.law.map (chartStage y j)

/-! Dropped by K33 (one input law); kept because files of P1637 and P1639 use these names. -/

/-- Two maps of the sphere, both with the compact-open Borel structure. -/
def MapPair : Type := SphereContinuous × SphereContinuous

instance mapPairMeasurable : MeasurableSpace MapPair :=
  @Prod.instMeasurableSpace _ _ (borel SphereContinuous) (borel SphereContinuous)

/-- The placements of w moved by the homeomorphism h, with the sphere, loops, marks and height of X. -/
def moved {Ω : Type} [MeasurableSpace Ω] (w : RawSurfaceData Ω) (h : ST1.Sphere ≃ₜ ST1.Sphere)
    (X : SurfaceInput) : RawSurfaceData Ω where
  primary :=
    { law := w.primary.law
      scale := w.primary.scale
      finite := w.primary.finite
      limit := w.primary.limit
      placement ω j := (w.primary.placement ω j).trans h }
  sphere _ := X.2.1.1
  height _ := X.2.1.2

/-- At the sample ω the homeomorphism carries the maps of w to the embedded input X: same tree; the moved maps converge
to the sphere of X; the limits of the moved cells lie in the cells of X. -/
def Carries {Ω : Type} [MeasurableSpace Ω] (w : RawSurfaceData Ω) (ω : Ω) (q : MapPair × SurfaceInput) : Prop :=
  ∃ h : ST1.Sphere ≃ₜ ST1.Sphere, (∀ z, q.1.1 z = h z) ∧ (∀ z, q.1.2 z = h.symm z) ∧
    q.2.1 = (w.primary.limit ω).tree ∧ (moved w h q.2).SpatialComparison ω ∧
    ∀ a i, (h '' spatialUpperLimit (fun j => finitePrimaryCell w.primary ω j a) ∩ ballUnion i).Nonempty →
      q.2.2.2 a i = true

/-- A random homeomorphism, drawn from the input alone, which carries every extraction over Λ to the input law Λ'. -/
def IsCarrier (Λ Λ' : Measure SurfaceInput) (K : Kernel SurfaceInput (MapPair × SurfaceInput)) : Prop :=
  IsMarkovKernel K ∧ (Λ.bind K).map Prod.snd = Λ' ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (w : RawSurfaceData Ω), Good Λ w →
    ∀ᵐ ω ∂w.primary.law, ∀ᵐ q ∂K (surfaceInput w ω), Carries w ω q

def CarriedExtraction : Prop :=
  ∀ (Λ : Measure SurfaceInput) (Ω₀ : Type) [MeasurableSpace Ω₀] (x : RawSurfaceData Ω₀)
    (K : Kernel SurfaceInput (MapPair × SurfaceInput)), IsRawChartExtraction x → IsCarrier Λ (inputLaw x) K →
    ∃ F : Measure FullStage → Measure FullStage,
      ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (w : RawSurfaceData Ω), Good Λ w →
        ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (y : RawSurfaceData Ω'),
          Good (inputLaw x) y ∧ y.primary.scale = w.primary.scale ∧
          ∀ j, y.primary.law.map (stageRead y j) = F (w.primary.law.map (stageRead w j))

end CriticalFK.P1599
