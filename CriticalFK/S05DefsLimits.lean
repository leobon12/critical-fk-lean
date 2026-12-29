import CriticalFK.S05DefsTransfer
import CriticalFK.S05DefsGeometry

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

abbrev AuxiliaryD := MarkedD × ℂ

def unitParentChart (d : MarkedD) (z : ℂ) : ℂ :=
  if z = 1 then d.2 else value (parentChart d (pt (S04.uncayley z)))

def auxiliaryRawField (γ : ℝ) (p : AuxiliaryD) : S04.StripField :=
  (pulledDisk γ p.1.1.1 (unitParentChart (p.1.1, p.2))).1

def auxiliaryMap (γ : ℝ) (p : AuxiliaryD) (z : ℂ) : ℂ :=
  if z = 1 then p.2 else
    unitParentChart (p.1.1, p.2)
      (S04.compactify (Complex.log (S04.uncayley z) + fieldGauge (auxiliaryRawField γ p)))

def auxiliaryState (γ : ℝ) (p : AuxiliaryD) : AuxiliaryD :=
  let h := chg γ quantumStrip (fun z => z + fieldGauge (auxiliaryRawField γ p))
    (auxiliaryRawField γ p)
  (((S04.diskState γ h, -1), primePreimage (auxiliaryMap γ p) p.1.2), 1)

def auxiliaryLaw (γ : ℝ) (z : Split) : Measure AuxiliaryD :=
  (S04.auxiliaryMarkLaw γ (total z) (z.1 / total z)).map (auxiliaryState γ)

def postSamples (e : E) (τ : E → ℝ≥0) : Measure (ℕ → ℂ) :=
  Measure.infinitePi fun n =>
    match e.remaining (dyadicAbove n (τ e)) with
    | none => Measure.dirac 0
    | some c => S04.lengthProbability c.boundary

def postSampleLaw (P : Measure E) (τ : E → ℝ≥0) : Measure (E × (ℕ → ℂ)) :=
  P.bind fun e => (postSamples e τ).map (fun b => (e, b))

def postAutoParameter (γ : ℝ) (τ : E → ℝ≥0) (n : ℕ) (p : E × (ℕ → ℂ)) : ℂ :=
  match p.1.remaining (dyadicAbove n (τ p.1)) with
  | none => 0
  | some c => auxiliaryMap γ ((c.disk, c.target), p.2 n) 0

/-- All good properties needed at stage n may be put into G n before the
selection. This generic density assertion has no exploration hypothesis. -/
def FullStartSets (G : ℕ → Set Split) : Prop :=
  ∀ n, MeasurableSet (G n) ∧ G n ⊆ positiveSplits ∧
    volume (positiveSplits \ G n) = 0

def GoodStartApproximation : Prop :=
  ∀ γ : ℕ → ℝ, (∀ n, Subcritical (γ n)) → Monotone γ →
  Tendsto γ atTop (𝓝 2) → ∀ G : ℕ → Set Split, FullStartSets G →
  ∀ z ∈ positiveSplits, ∃ zn : ℕ → Split,
    (∀ n, zn n ∈ G n ∧ dist (zn n) z < 1 / ((n : ℝ) + 1)) ∧
    Tendsto zn atTop (𝓝 z) ∧
    S04.WeakLaw atTop (fun n => auxiliaryLaw (γ n) (zn n)) (auxiliaryLaw 2 z)

/-- Factorization at a selected stopping jump. Its time has a diffuse law, so the
integrals are on the sample space, see `MarkedFactorizationOn`. -/
def StoppingFactorization : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ᵐ z ∂volume.restrict positiveSplits,
  ∀ τ : E → ℝ≥0, IsCompletedLengthStop (pinchExplorationLaw γ z) τ →
  (∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (τ e) → SelectedJump e (τ e)) →
  MarkedFactorizationOn γ ((J γ z).prod (branchLaw (kappa γ)))
    (fun p => pinchRun γ p.1 p.2) τ (completedStopPast (pinchExplorationLaw γ z) τ)

example (p : AuxiliaryD) (γ : ℝ) : (auxiliaryState γ p).2 = 1 := rfl
example (γ : ℝ) (p : AuxiliaryD) : auxiliaryMap γ p 1 = p.2 := by
  simp [auxiliaryMap]

end CriticalFK.S05
