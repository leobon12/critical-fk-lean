import CriticalFK.P1020Plan
import CriticalFK.P223Standard

/-! Separate the measurable geometric reduction, the fresh marginal,
and preservation of the full conditional record under disintegration. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1096
open S10 P801

abbrev ParentCode := (Window × ℝ) × Bool

def nodeCode (U : Window) (c : ℝ) (s : Address) (h : Fld U) : ParentCode :=
  (S43.nodeState U c h s, decide (S43.ActiveNode U c h s))

/-- A standard Borel realization of a marked random parent. Its field
marginal is still the original, unconditioned disk field. The countably
generated record contains the parent, the second cell and the marked event.
The harmonic representative need not itself be a measurable random map. -/
structure ParentSample where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  P : Measure Ω
  [probability : IsProbabilityMeasure P]
  U : Window
  bounded : S43.BoundedDisk U
  c : ℝ
  s : Address
  h : Ω → Fld U
  measurable_h : Measurable h
  law_h : P.map h = gffLaw U (fun _ => c)
  record : MeasurableSpace Ω
  countable_record : @MeasurableSpace.CountablyGenerated Ω record
  parent : Ω → ParentCode
  measurable_parent : Measurable[record] parent
  parent_spec : ∀ᵐ ω ∂P, parent ω = nodeCode U c s (h ω)
  G : Set Ω
  E : Ω → Window
  e : Ω → ℝ
  g : Ω → Fld U
  v : Ω → ℂ → ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  measurable_E : Measurable[record] E
  measurable_e : Measurable[record] e
  full : FullRecordOn (mΩ := mΩ) record P U G h g
    (fun ω => (parent ω).1.1 ⊓ E ω)
  active : ∀ᵐ ω ∂P, ω ∈ G → (parent ω).2 = true
  mean : ∀ᵐ ω ∂P, ω ∈ G →
    Harmonic (points ((parent ω).1.1 ⊓ E ω)) (v ω) ∧
    ∀ φ : Test U, tsupport φ ⊆ points ((parent ω).1.1 ⊓ E ω) →
      g ω φ = ∫ z, v ω z * φ z
  bounds : ∀ᵐ ω ∂P, ω ∈ G →
    2 * heightGap ≤ σ * (e ω - (parent ω).1.2) ∧
    ∀ z ∈ points ((parent ω).1.1 ⊓ E ω),
      0 ≤ σ * (v ω z - (parent ω).1.2) ∧
      σ * (v ω z - (parent ω).1.2) ≤ σ * (e ω - (parent ω).1.2)
  trace : ∀ᵐ ω ∂P, ω ∈ G → BoundaryTraceOn U (g ω) (E ω) (parent ω).1.1 (e ω)
  arc : ∀ᵐ ω ∂P, ω ∈ G →
    ProperBoundaryComponent (onSphere (parent ω).1.1) (onSphere (E ω))
  not_contained : ∀ᵐ ω ∂P, ω ∈ G → ¬ E ω ≤ (parent ω).1.1

attribute [instance] ParentSample.mΩ ParentSample.standard ParentSample.probability

def ParentSample.fibre (X : ParentSample) : Kernel ParentCode X.Ω :=
  haveI : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  condDistrib id X.parent X.P

instance (X : ParentSample) : IsMarkovKernel X.fibre := by
  unfold ParentSample.fibre
  infer_instance

def ParentSample.law (X : ParentSample) (x : X.Ω) : Measure X.Ω :=
  X.fibre (X.parent x)

instance (X : ParentSample) (x : X.Ω) : IsProbabilityMeasure (X.law x) := by
  unfold ParentSample.law
  infer_instance

/-- Everything which passes from the full intersection record to a fibre.
Freshness of the field marginal is deliberately a separate proposition. -/
structure FibreIntersection (X : ParentSample) (x : X.Ω) : Prop where
  full : FullRecordOn X.record (X.law x) (X.parent x).1.1 X.G
    (fun y => restrictField (X.parent x).1.1 (X.h y))
    (fun y => restrictField (X.parent x).1.1 (X.g y))
    (fun y => (X.parent x).1.1 ⊓ X.E y)
  mean : ∀ᵐ y ∂X.law x, y ∈ X.G →
    Harmonic (points ((X.parent x).1.1 ⊓ X.E y)) (X.v y) ∧
    ∀ φ : Test (X.parent x).1.1,
      tsupport φ ⊆ points ((X.parent x).1.1 ⊓ X.E y) →
      restrictField (X.parent x).1.1 (X.g y) φ = ∫ z, X.v y z * φ z
  bounds : ∀ᵐ y ∂X.law x, y ∈ X.G →
    2 * heightGap ≤ X.σ * (X.e y - (X.parent x).1.2) ∧
    ∀ z ∈ points ((X.parent x).1.1 ⊓ X.E y),
      0 ≤ X.σ * (X.v y z - (X.parent x).1.2) ∧
      X.σ * (X.v y z - (X.parent x).1.2) ≤ X.σ * (X.e y - (X.parent x).1.2)
  trace : ∀ᵐ y ∂X.law x, y ∈ X.G →
    BoundaryTraceOn (X.parent x).1.1 (restrictField (X.parent x).1.1 (X.g y))
      (X.E y) (X.parent x).1.1 (X.e y)
  arc : ∀ᵐ y ∂X.law x, y ∈ X.G →
    ProperBoundaryComponent (onSphere (X.parent x).1.1) (onSphere (X.E y))
  not_contained : ∀ᵐ y ∂X.law x, y ∈ X.G → ¬ X.E y ≤ (X.parent x).1.1

end CriticalFK.P1096
