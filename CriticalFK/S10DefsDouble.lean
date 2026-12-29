import CriticalFK.S10DefsObservations

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def CoordinateBall (B : Window) : Prop :=
  ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ points B = Metric.ball z r

def IsMarkedArcIntensity (p : Bool) (B : Window)
    (K : Kernel AuxiliaryField (Wall × ArcData)) : Prop :=
  IsSFiniteKernel K ∧ auxiliaryLaw.compProd K =
    (arcCampbell p B).map (fun x => (x.1.1.1, (x.1.2, x.2)))

def markedArcIntensity (p : Bool) (B : Window) : Kernel AuxiliaryField (Wall × ArcData) :=
  Classical.epsilon (IsMarkedArcIntensity p B)

abbrev DoubleSample := AuxiliaryField × (Wall × (Wall × ArcData))
def doubleLaw (p q : Bool) (B : Window) : Measure DoubleSample :=
  auxiliaryLaw.compProd ((loopIntensity p).prod (markedArcIntensity q B))

def DoubleSample.outer (x : DoubleSample) : Wall := x.2.1
def DoubleSample.inner (x : DoubleSample) : Wall := x.2.2.1
def DoubleSample.observed (x : DoubleSample) : ArcData := x.2.2.2
def DoubleSample.lift (x : DoubleSample) : PlaneField := liftAtWall x.1 x.outer
def DoubleSample.level (x : DoubleSample) : ℝ := actualLevel x.lift x.inner
def DoubleSample.arm (x : DoubleSample) : Curve := complementaryArm x.inner x.observed.arc

def prefixArc (x : DoubleSample) (S : PrefixStop) : Curve :=
  x.observed.arc.join (S.cut x.arm)

def initialRecord (x : DoubleSample) : PairRecord := (x.outer, x.observed, x.level)
def prefixRecord (x : DoubleSample) (S : PrefixStop) : PairRecord :=
  (x.outer, ⟨prefixArc x S, x.observed.level⟩, x.level)

def ValidPair (r : PairRecord) (s : Side) : Prop :=
  r.1.Valid ∧ r.2.1.arc.Simple ∧ r.2.1.arc.Nontrivial ∧
    r.2.1.arc.start ≠ r.2.1.arc.finish ∧ PairDisjoint (r.1, r.2.1) s

/-- Full conditional Gaussian law, in a single real lift and with all labels
retained in R. All finite combinations of tests are included. -/
def PairGaussian (M : Measure DoubleSample) (R : DoubleSample → PairRecord) (s : Side) : Prop :=
  ∀ E : Set PairRecord, MeasurableSet E → M (R ⁻¹' E) < ∞ →
    (∀ r ∈ E, ValidPair r s) → ∀ φ : PlaneTest,
    (∀ r ∈ E, tsupport φ ⊆ points (pairDomain (r.1, r.2.1) s)) →
      (∫ x in R ⁻¹' E, cis (x.lift φ) ∂M) =
        ∫ x in R ⁻¹' E,
          charGaussian (∫ z, pairHarmonic (R x) s z * φ z)
            (greenCov (points (pairDomain ((R x).1, (R x).2.1) s)) φ φ) ∂M

/-- A first contact is strictly before the arm ends; its preceding open part
is interior and the artificial target is therefore excluded automatically. -/
def FirstContact (x : DoubleSample) (s : Side) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x.arm.run t ∈ x.outer.loop.trace ∧
    ∀ u ∈ Ioo 0 t, x.arm.run u ∈ x.outer.side s

def arcRemainder (x : ArcSample) : Curve := complementaryArm x.1.2 x.2.arc
def extendedArcData (x : ArcSample) (S : PrefixStop) : ArcData :=
  ⟨x.2.arc.join (S.cut (arcRemainder x)), x.2.level⟩
def arcPrefixRecord (x : ArcSample) (S : PrefixStop) : ArcData × ArcData :=
  (x.2, extendedArcData x S)

example (x : DoubleSample) : (initialRecord x).2.2 = x.level := rfl

end CriticalFK.S10
