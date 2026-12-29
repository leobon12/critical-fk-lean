import CriticalFK.S08DefsCountable
import CriticalFK.S08DefsPalmTranslation

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.S08

/-- P5.9b/d selection substep, pp.67–69. Riemann maps are genuine maps
almost surely; the scalar and length kernels used by Campbell integration are
measurable. These are conclusions for total selectors, not constructor fields.
from: X_RiemannMapping, X_KWSphere, S01.L2_3, S04.L4_1. -/
def U5_9_chain_adapters : Prop :=
  ∀ ν νdisk, SimpleCLEFamily ν νdisk →
    (∀ κ ∈ Ioc (8 / 3 : ℝ) 4, ∀ᵐ Γ ∂ν κ,
      ∀ i : ST3.Occurrence Γ, surroundsZero (ST3.occurrenceLoop i) →
        RiemannMapAtZero (ST3.occurrenceLoop i) (interiorMap (ST3.occurrenceLoop i))) ∧
    Measurable (fun x : ST3.LoopCollection × ST3.Loop => nextDrop x.1 x.2) ∧
    ∀ γ, S04.Subcritical γ ∨ γ = 2 →
      Measurable (fun x : ℝ × S01.ShapeSample × ChainShape => seamLength γ x.1 x.2.1 x.2.2) ∧
      Measurable (fun x : ℝ × S01.ShapeSample × ChainShape => lateralLengthAt γ x.1 x.2.1 x.2.2)

/-- L5.10/P5.11 kernel substep, pp.73–74. All fork selections and finite
route kernels have their actual product sigma algebras. The cadlag fallback
in redirectCorner agrees with its intended concatenation everywhere.
The same-field kernel is measurable on the measurable set of VALID data (positive
split, labels inside the open sides); nothing is specified about the selected
exploration for other data. from: elementary cadlag concatenation, debut measurability, S07.L5_1,
U5_11_finite_induction (which must not use this statement). -/
def U5_11_route_adapters : Prop :=
  Measurable peelingSequenceLaw ∧
  (∀ k, Measurable (fun x : SideLengths × (Fin k → DiscreteRequest) =>
    finiteRouteLaw x.1 x.2)) ∧
  (∀ a u, Measurable (fun v : S07.CornerPath => swallowingTime v a u)) ∧
  (∀ a u, Measurable (fun x : S07.CornerPath × S07.CornerPath =>
    redirectCorner x.1 x.2 a u)) ∧
  (∀ v child a u t, (redirectCorner v child a u).2.val t = redirectedValues v child a u t) ∧
  (∀ k fuel, Measurable (fun x : (ℝ × ℝ) × (Fin k → RealRequest) =>
    realTargetTreeLaw fuel x.1 x.2)) ∧
  (∀ k, MeasurableSet {x : (ℝ × ℝ) × (Fin k → RealRequest) |
    x.1 ∈ F04.positiveQuadrant ∧ ValidRequests x.1 x.2}) ∧
  ∀ k, Measurable (fun x : {x : (ℝ × ℝ) × (Fin k → RealRequest) |
      x.1 ∈ F04.positiveQuadrant ∧ ValidRequests x.1 x.2} => sameFieldFamilyLaw x.1.1 x.1.2)

/-- P5.11 countable-exhaustion substep, pp.73–74. All finite target and fresh
component marginals are realized in ONE coupling. Consistency and a suitable
Polish local-record coding must be proved in this step, not assumed away.
from: L5_10f, U5_11_finite_induction, U5_11_coalescing, U5_11_projective,
U5_11_route_adapters. -/
def U5_11_countable : Prop := CountableTargetCoupling ∧ CountableFreshCoupling

end CriticalFK.S08
