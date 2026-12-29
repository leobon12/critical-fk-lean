import CriticalFK.ST4Finite
import CriticalFK.I01DefsFinite
import CriticalFK.S09DefsPlacements
import CriticalFK.S16StatementsConformal
import CriticalFK.S22DefsJoint

/-! Spatial part of the common coupling. No metric convergence is part of
its defining predicate. Placements, marks and samples always share one law. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

structure SpatialData (Ω : Type) [MeasurableSpace Ω] where
  index : ℕ → ℕ
  law : Measure Ω
  finite : (j : ℕ) → Ω → FiniteSample (index j)
  limit : Ω → S09.SphereSample
  placement : (ω : Ω) → (j : ℕ) →
    ST1.FlagSphere (ST1.representative (finite j ω).1.1).1.val ≃ₜ ST3.Sphere

namespace SpatialData
variable {Ω : Type} [MeasurableSpace Ω]

def unmarked (x : SpatialData Ω) (ω : Ω) (j : ℕ) : S09.FiniteSample :=
  ⟨ST4.size (x.index j), (x.finite j ω).1⟩

/-- The homeomorphism is determined by an exact equality to φ ∘ H⁻¹.
The identity guard is only for failure of the finite uniformization theorem. -/
def coordinate (x : SpatialData Ω) (ω : Ω) (j : ℕ) : ST2.Sphere ≃ₜ ST2.Sphere :=
  if h : ∃ f : ST2.Sphere ≃ₜ ST2.Sphere, ∀ z,
    f z = ST4.uniformization (ST1.representative (x.finite j ω).1.1).1
      (x.finite j ω).1.2 ((x.placement ω j).symm z)
  then h.choose else Homeomorph.refl _

def finiteMarks (x : SpatialData Ω) (ω : Ω) (j : ℕ) : Fin 3 → ST3.Sphere :=
  fun i => x.placement ω j ((x.finite j ω).1.2.val i)

def marks (x : SpatialData Ω) (ω : Ω) := (x.limit ω).2

def state (x : SpatialData Ω) (ω : Ω) : ST2.State :=
  ST2.resampledState (x.limit ω).1.1 (x.marks ω)

def loops (x : SpatialData Ω) (ω : Ω) : ST3.LoopCollection :=
  ST3.mapCollection (S16.prescribedNormalization (x.marks ω)) (x.limit ω).1.2

def target (x : SpatialData Ω) (ω : Ω) : ST2.State × ST3.LoopCollection :=
  (x.state ω, x.loops ω)

def ConformalInput (x : SpatialData Ω) : Prop :=
  S16.ConformalInput x.law x.coordinate x.finiteMarks x.marks

def CoordinateLimit (x : SpatialData Ω) : Prop :=
  ∀ᵐ ω ∂x.law,
    TendstoUniformly (fun j => x.coordinate ω j)
      (S16.prescribedNormalization (x.marks ω)) atTop ∧
    TendstoUniformly (fun j => (x.coordinate ω j).symm)
      (S16.prescribedNormalization (x.marks ω)).symm atTop ∧
    S16.CoordinateTransfer (x.coordinate ω) (S16.prescribedNormalization (x.marks ω))

end SpatialData

/-- Clause list for the spatial core. Finite laws include all independent
tapes; limit law includes the three area marks before normalization. The
placement is the very witness used in all five comparison clauses. -/
def IsSpatialExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) : Prop :=
  StrictMono x.index ∧ IsProbabilityMeasure x.law ∧
  (∀ j, Measurable (x.finite j) ∧ x.law.map (x.finite j) = finiteLaw (x.index j)) ∧
  Measurable x.limit ∧ x.law.map x.limit = S09.sphereSamplingLaw ∧
  (∀ᵐ ω ∂x.law,
    (∀ j, S09.PositivePlacement (x.unmarked ω j) (x.placement ω j)) ∧
    S09.placedFlagMesh (x.unmarked ω) (x.placement ω) ∧
    S09.FiniteWeakly (fun j => S09.placedArea (x.unmarked ω j) (x.placement ω j))
      ((x.limit ω).1.1.2 : Measure ST3.Sphere) ∧
    S09.FullLoopComparison (x.unmarked ω) (x.limit ω) (x.placement ω) ∧
    ∀ i, Tendsto (fun j => x.finiteMarks ω j i) atTop (𝓝 (x.marks ω i)))

/-- A pure carrier conversion. Its guard requires only local finiteness, not
any probabilistic or geometric estimate. The compatibility statement must
show that no occurrence is lost and that this is the inverse of S22's map. -/
def oldMultiplicity (Γ : ST3.LoopCollection) (l : ST1.NonconstantLoop) : ℕ :=
  match S22.convertLoop l with
  | some k => Γ.multiplicity k
  | none => 0

def oldLoops (Γ : ST3.LoopCollection) : ST1.LoopCollection :=
  if h : ∀ ε : ℝ, 0 < ε →
      {l : ST1.NonconstantLoop | ε < ST1.loopDiameter l.val ∧ oldMultiplicity Γ l ≠ 0}.Finite
  then ⟨oldMultiplicity Γ, h⟩ else ST1.collectionOfMultiset 0

def identifiedTriple (z : ST2.State × ST3.LoopCollection) :=
  (z.1.1, z.1.2, z.2)

def identifiedTripleLaw :=
  ((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)).map
    identifiedTriple

/-- S19 receives no independent field, loop law, factor or sample reader.
The scalar is a deterministic conclusion parameter of the rigidity theorem. -/
def jointExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ) : S19.JointExtraction Ω where
  index := x.index
  sample j ω := (x.finite j ω).1
  field ω := (x.state ω).1
  metric ω := ST2.criticalMetric D (x.state ω).1
  area ω := (x.state ω).2
  loops ω := x.loops ω
  identifiedLaw := identifiedTripleLaw
  excluded ω := Finset.univ.image ST2.standardMarks ∪
    Finset.univ.image (fun i => S16.prescribedNormalization (x.marks ω) (ST2.standardMarks i))
  factor := c

end CriticalFK.I01
