import CriticalFK.P801LimitDefs
import CriticalFK.P203GenerationRecovery
import CriticalFK.P208Sampling

/-! Recovery is universal over preliminary witnesses, including the
epsilon-selected one. No determination is built into these interfaces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

/-- Earlier finite generations AND the exterior in a wall-normalized lift.
The marked wall is retained. The record does not contain later layers. -/
def palmPast (L : PalmSample → PlaneField) (s : Side) (n : ℕ) :
    MeasurableSpace PalmSample :=
  MeasurableSpace.comap Prod.snd inferInstance ⊔
  (⨆ m : {m : ℕ // m ≤ n}, MeasurableSpace.comap
    (fun x => P203.generationLayer (sideWindow x.2 s) (x.2.datum s) m
      (restrictField (sideWindow x.2 s) (L x))) inferInstance) ⊔
  ⨆ φ : PlaneTest, MeasurableSpace.comap (fun x =>
    if Disjoint (tsupport φ) (points (sideWindow x.2 s)) then L x φ else 0)
      inferInstance

/-- Full finite-layer characters: tests may cross ALL the finite carpets.
Finite-mass record events make the identity meaningful under Campbell.
Polarization yields joint independence of finitely many surviving fillings. -/
def PalmFresh (Q : Measure WallSample) (L : PalmSample → PlaneField) : Prop :=
  ∀ (s : Side) (n : ℕ) (E : Set PalmSample),
    MeasurableSet[palmPast L s n] E → wallCampbell Q E < ∞ →
    ∀ φ : PlaneTest, (∀ x ∈ E, tsupport φ ⊆ points (sideWindow x.2 s)) →
    (∫ x in E, cis (L x φ) ∂wallCampbell Q) =
      ∫ x in E,
        let U := sideWindow x.2 s
        let A := P203.generationLayer U (x.2.datum s) n (restrictField U (L x))
        charGaussian (∫ z, layerMean U A z * φ z)
          (greenCov (points U \ A.trace) φ φ) ∂wallCampbell Q

/-- Full Gibbs hierarchy for a spherical law. The first clause supplies
samplewise geometric realizations. The Palm clauses supply measurable
normalized lifts, canonical addressed side trees, and the full earlier
records needed by locality and finite-layer recovery. -/
def FullSphereGibbs (Q : Measure WallSample) : Prop :=
  (∀ᵐ x ∂Q, ∃ h : PlaneField, IsRealLift x.1 h ∧ SphericalHierarchy h x.2) ∧
  ∃ L : PalmSample → PlaneField, Measurable L ∧
    (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) ∧
    (∀ᵐ x ∂wallCampbell Q, ∀ s, ∃ D : JordanHierarchy,
      SideTree (L x) x.1.2 x.2 s D ∧
      RealizesHierarchy (diskHierarchy (sideWindow x.2 s) (x.2.datum s)
        (restrictField (sideWindow x.2 s) (L x))) D) ∧
    PalmFresh Q L

def UniversalGibbs : Prop :=
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q → FullSphereGibbs Q

def LocalRecovery (Q : Measure WallSample) : Prop :=
  ∀ n : ℕ, ∃ R : WallSystem → LocalAuxiliaryField (P203.fieldBall n),
    Measurable R ∧ ∀ᵐ x ∂Q, R x.2 = localField (P203.fieldBall n) x.1

/-- The probabilistic part of determination produces this certificate;
the deterministic rerooting theorem then identifies physical systems. -/
def GlobalPairSample (S T : WallSystem) : Prop :=
  ∃ (h k : PlaneField) (j : ℤ),
    SphericalHierarchy h S ∧ SphericalHierarchy k T ∧
    CellComparison univ h k S T ((j : ℝ) * commonPeriod) ∧
    CellComparison univ k h T S (-((j : ℝ) * commonPeriod)) ∧
    SmallCommonCells univ S T

/-- Two arbitrary preliminary witnesses, with their ACTUAL conditional
product law. A favorable alternate coupling is insufficient. -/
def ConditionalCoalescence : Prop :=
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    FullSphereGibbs Q → FullSphereGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L), GlobalPairSample x.2.1 x.2.2

def exteriorPairLaw (U : Window) :
    Measure (LocalAuxiliaryField U × (AuxiliaryField × AuxiliaryField)) :=
  (auxiliaryLaw.map (localField U)).compProd ((exteriorKernel U).prod (exteriorKernel U))

/-- Only samplewise hypotheses for the two independent topology lemmas.
The local assertion concerns the exact exterior-kernel pair law, so it
can be pulled back to EVERY CountableExtensions experiment. -/
def PairRealization : Prop :=
  (∀ (U : Window) (p : Bool), ∀ᵐ x ∂exteriorPairLaw U,
    LocalSample (onSphere U) (walls p x.2.1) (walls p x.2.2)) ∧
  ∀ᵐ J ∂auxiliaryLaw, ContactSample J (walls false J) (walls true J)

/-- A transported coupling before unrooted identification. Both margins
are explicit collection laws, while the certificate still distinguishes
the two choices of root. This avoids assuming Mobius invariance in the
construction or counting-Palm argument. -/
def TransportPair (ν : ProbabilityMeasure ST3.LoopCollection)
    (f : ST3.Sphere ≃ₜ ST3.Sphere) : Prop :=
  ∃ P : Measure (WallSystem × WallSystem), IsProbabilityMeasure P ∧
    P.map (fun x => unmarked x.1) = (ν : Measure _) ∧
    P.map (fun x => unmarked x.2) = (ν.map (ST3.mapCollection f) : Measure _) ∧
    ∀ᵐ x ∂P, ValidSystem false x.1 ∧ ValidSystem false x.2 ∧
      ∃ (a b : ST3.Sphere) (h k : PlaneField) (j : ℤ),
        RootExhaustion a x.1 ∧ RootExhaustion b x.2 ∧
        RootedSphereHierarchy a h x.1 ∧ RootedSphereHierarchy b k x.2 ∧
        RootedComparison a b h k x.1 x.2 ((j : ℝ) * commonPeriod) ∧
        RootedComparison b a k h x.2 x.1 (-((j : ℝ) * commonPeriod)) ∧
        SeparatorComparison a b h k x.1 x.2 ((j : ℝ) * commonPeriod) ∧
        SeparatorComparison b a k h x.2 x.1 (-((j : ℝ) * commonPeriod)) ∧
        SmallCommonCells univ x.1 x.2

def GeneratorTransport : Prop :=
  ∃ ν : ProbabilityMeasure ST3.LoopCollection, S43.IsWholePlaneNestedCLE4 ν ∧
    (∀ (a b : ℂ) (ha : a ≠ 0), TransportPair ν (P38.affineSphere a b ha)) ∧
    TransportPair ν IGBlueprint.Lib.SphereTopology.invertHomeo

end CriticalFK.P801
