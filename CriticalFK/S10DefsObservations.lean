import CriticalFK.S10DefsPalm
import IGBlueprint.Couplings

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def DirectedOn (W : Wall) (a : Curve) : Prop :=
  ∃ θ t : ℝ, 0 < t ∧ t < 2 * Real.pi ∧
    a = Curve.ofFun (fun u => sideChart W .left (cpt (θ + u * t)))

def ProperArc (B : Window) (W : Wall) (a : Curve) : Prop :=
  a.Simple ∧ a.start ≠ a.finish ∧ DirectedOn W a ∧
  IsComp (W.loop.trace ∩ onSphere B) a.openTrace ∧
  a.start ∈ frontier (onSphere B) ∧ a.finish ∈ frontier (onSphere B)

def ArcEnumeration (B : Window) (W : Wall) (F : ℕ → Option Curve) : Prop :=
  (∀ a, ProperArc B W a ↔ ∃ n, F n = some a) ∧
  ∀ n m a, F n = some a → F m = some a → n = m

/-- Choose a single measurable enumerator, rather than pointwise arbitrary
enumerations which could destroy the Campbell map's measurability. -/
def ArcEnumerator (B : Window) (F : Wall → ℕ → Option Curve) : Prop :=
  Measurable F ∧ ∀ W, W.Valid → ArcEnumeration B W (F W)

def arcEnumeration (B : Window) : Wall → ℕ → Option Curve :=
  Classical.epsilon (ArcEnumerator B)

structure ArcData where
  arc : Curve
  level : ℤ

instance : MeasurableSpace ArcData :=
  MeasurableSpace.comap (fun a : ArcData => (a.arc, a.level)) inferInstance

def arcAt (B : Window) (W : Wall) (n : ℕ) : ArcData :=
  ⟨(arcEnumeration B W n).getD (Curve.const (pt 0)), W.level⟩

abbrev ArcSample := PalmSample × ArcData

def arcCampbell (p : Bool) (B : Window) : Measure ArcSample :=
  Measure.sum (fun n : ℕ => ((wallCampbell (preliminaryLaw p)).restrict
    {x | (arcEnumeration B x.2 n).isSome}).map (fun x => (x, arcAt B x.2 n)))

def IsArcIntensity (p : Bool) (B : Window) (K : Kernel AuxiliaryField ArcData) : Prop :=
  IsSFiniteKernel K ∧
    auxiliaryLaw.compProd K = (arcCampbell p B).map (fun x => (x.1.1.1, x.2))

def arcIntensity (p : Bool) (B : Window) : Kernel AuxiliaryField ArcData :=
  Classical.epsilon (IsArcIntensity p B)

def complementaryArm (W : Wall) (a : Curve) : Curve :=
  Classical.epsilon (fun b : Curve => DirectedOn W b ∧ b.start = a.finish ∧
    b.finish = a.start ∧ b.trace ∪ a.trace = W.loop.trace ∧
      Disjoint a.openTrace b.openTrace)

def slitChart (a : Curve) : SphereMap :=
  Classical.epsilon (fun f => ChordChart f a.traceᶜ a.finish a.start)

def complementaryArmLaw (a : Curve) : Measure Curve :=
  (paired 4 (Word.adjacent 0 0)).map (fun x => x.1.map (slitChart a))

def slitWindow (a : Curve) : Window := win (pt ⁻¹' a.traceᶜ)

def slitRoundChart (a : Curve) : SphereMap :=
  slitChart a ∘ atInfinity (fun z : ℂ => Complex.I * (1 + z) / (1 - z))

def slitMean (a : ArcData) (z : ℂ) : ℝ :=
  integerHeight a.level + heightGap - 2 * heightGap / Real.pi *
    (localCoord (InverseOn (slitChart a.arc) half) z).arg

/-- Minkowski content is a limit, not an assumed positive finite value.
Only proper arcs have their positivity/finite-mass assertion in U6.1d. -/
def arcContent (a : Curve) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ =>
    (volume {z : ℂ | ∃ w ∈ a.finiteTrace, dist z w < ε}).toReal / Real.sqrt ε)

def finiteWindow {X : Type} [MeasurableSpace X] (M : Measure X) (A : Set X) : Measure X :=
  (M A)⁻¹ • M.restrict A

/-- Two observations are sampled independently CONDITIONAL ON THE FIELD.
Their shared field is retained only once. -/
def twoObservationLaw (p q : Bool) (B : Window) : Measure (AuxiliaryField × (Wall × ArcData)) :=
  auxiliaryLaw.compProd ((loopIntensity p).prod (arcIntensity q B))

def pairDomain (x : Wall × ArcData) (s : Side) : Window :=
  win (points (sideWindow x.1 s) \ x.2.arc.finiteTrace)

def PairDisjoint (x : Wall × ArcData) (s : Side) : Prop :=
  x.2.arc.trace ⊆ x.1.side s ∧ Disjoint x.1.loop.trace x.2.arc.trace

/-- Actual relative arc level, read in the lift fixed at the OUTER loop. -/
def relativeArcLevel (J : AuxiliaryField) (W : Wall) (a : ArcData) : ℝ :=
  Classical.epsilon (fun c => ∃ V,
    a.arc.trace ⊆ V.loop.trace ∧ DirectedOn V a.arc ∧
      IsActualLevel (liftAtWall J W) V c)

abbrev PairRecord := Wall × ArcData × ℝ

def pairRecord (x : AuxiliaryField × (Wall × ArcData)) : PairRecord :=
  (x.2.1, x.2.2, relativeArcLevel x.1 x.2.1 x.2.2)

/-- The bounded extension is characterized by its two conformal distributional
traces. Uniqueness and existence are obligations in U6.1f. -/
def PairHarmonic (r : PairRecord) (s : Side) (u : ℂ → ℝ) : Prop :=
  LocallyIntegrable u volume ∧ Harmonic (points (pairDomain (r.1, r.2.1) s)) u ∧
  (∃ C : ℝ, ∀ z ∈ points (pairDomain (r.1, r.2.1) s), |u z| ≤ C) ∧
  AngularTrace (regular ⊤ u) (sideChart r.1 s) (r.1.datum s) ∧
  ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
    Tendsto (fun n => (regular ⊤ u)
      (transportedSleeve ⊤ (slitRoundChart r.2.1.arc) θ n ψ)) atTop
      (𝓝 (∫ t, (r.2.2 + heightGap *
        (if (cis (θ + t)).im > 0 then -1 else 1)) * ψ t))

def pairHarmonic (r : PairRecord) (s : Side) : ℂ → ℝ :=
  Classical.epsilon (PairHarmonic r s)

example {X : Type} [MeasurableSpace X] (M : Measure X) :
    finiteWindow M ∅ = 0 := by simp [finiteWindow]
example (B : Window) :
    (∃ F, ArcEnumerator B F) → ArcEnumerator B (arcEnumeration B) :=
  Classical.epsilon_spec

end CriticalFK.S10
