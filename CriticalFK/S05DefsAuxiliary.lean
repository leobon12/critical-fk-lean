import CriticalFK.S05DefsLimits

/-! Closed auxiliary chart: exp/log formulas at the two strip ends must be
filled by their actual limits because `Complex.log 0 = 0`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def auxiliaryClosedMap (γ : ℝ) (p : AuxiliaryD) (z : ℂ) : ℂ :=
  if z = -1 then p.1.1.2 else auxiliaryMap γ p z

def auxiliaryClosedState (γ : ℝ) (p : AuxiliaryD) : AuxiliaryD :=
  let h := chg γ quantumStrip (fun z => z + fieldGauge (auxiliaryRawField γ p))
    (auxiliaryRawField γ p)
  (((S04.diskState γ h, -1), primePreimage (auxiliaryClosedMap γ p) p.1.2), 1)

def auxiliaryClosedLaw (γ : ℝ) (z : Split) : Measure AuxiliaryD :=
  (S04.auxiliaryMarkLaw γ (total z) (z.1 / total z)).map (auxiliaryClosedState γ)

def PrescribedStartApproximation : Prop :=
  ∀ γ : ℕ → ℝ, (∀ n, Subcritical (γ n)) → Monotone γ →
  Tendsto γ atTop (𝓝 2) → ∀ G : ℕ → Set Split, FullStartSets G →
  ∀ z ∈ positiveSplits, ∃ zn : ℕ → Split,
    (∀ n, zn n ∈ G n ∧ dist (zn n) z < 1 / ((n : ℝ) + 1)) ∧
    Tendsto zn atTop (𝓝 z) ∧
    S04.WeakLaw atTop (fun n => auxiliaryClosedLaw (γ n) (zn n))
      (auxiliaryClosedLaw 2 z)

example (γ : ℝ) (p : AuxiliaryD) : auxiliaryClosedMap γ p (-1) = p.1.1.2 := by
  simp [auxiliaryClosedMap]
example (γ : ℝ) (p : AuxiliaryD) : auxiliaryClosedMap γ p 1 = p.2 := by
  norm_num [auxiliaryClosedMap, auxiliaryMap]

end CriticalFK.S05
