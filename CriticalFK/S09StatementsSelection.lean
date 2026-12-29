import CriticalFK.S09StatementsReservoir
import CriticalFK.S09DefsPlacements
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- Opposite-side reservoirs preserve vanishing outside error probabilities
under exact-size counting, without claiming independence after conditioning.
from: U5_18b, L5_12, L5_14, E5_3. -/
def ConditionedErrorTransfer : Prop :=
  ∀ (O : Type) [MeasurableSpace O] (ρ : ℕ → Measure O)
    (p N : ℕ → O → ℕ) (E : ℕ → Set O),
    (∀ n, IsFiniteMeasure (ρ n)) → (∀ n, Measurable (p n)) →
    (∀ n, Measurable (N n)) → (∀ n, MeasurableSet (E n)) →
    ∀ a b, 0 < a → a < b →
    (∀ᶠ n in atTop, ∀ᵐ o ∂ρ n,
      a ≤ p n o / S03.B n ∧ p n o / S03.B n ≤ b ∧ N n o % 2 = p n o % 2) →
    Tendsto (fun n => ρ n (E n)) atTop (𝓝 0) →
    Tendsto (fun n => exactVolumeIntensity (outsideFillings (ρ n) (p n))
      (outsideTotal (N n)) n (Prod.fst ⁻¹' E n)) atTop (𝓝 0)

/-- General disintegration lift: sample actual continuum geometry with its
original joint law, independently of additional lattice readouts conditional
on the shared abstract data. This is not welding uniqueness.
from: X_Disintegration. -/
def ActualGeometryDisintegration : Prop :=
  ∀ (A G D : Type) [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableSpace D] [StandardBorelSpace D]
    (J : Measure (A × G)) (Q : Measure (A × D)),
    IsProbabilityMeasure J → IsProbabilityMeasure Q →
    J.map Prod.fst = Q.map Prod.fst →
    ∃ (K : A → Measure G) (R : Measure (A × G × D)), Measurable K ∧
      IsProbabilityMeasure R ∧
      R.map (fun x => (x.1, x.2.1)) = J ∧
      R.map (fun x => (x.1, x.2.2)) = Q ∧
      R = Q.bind (fun x => (K x.1).map (fun g => (x.1, g, x.2))) ∧
      ∀ᵐ a ∂J.map Prod.fst, IsProbabilityMeasure (K a)

/-- Required countable density theorem, explicitly separated from measurable
search. The topology is uniform, and the family preserves orientation.
from: finite triangulations, rational PL approximation in fixed charts. -/
def PositiveHomeomorphismDensity : Prop :=
  ∃ H : ℕ → ST3.Sphere ≃ₜ ST3.Sphere,
    (∀ k, ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨H k, (H k).continuous⟩) ∧
    ∀ f : ST3.Sphere ≃ₜ ST3.Sphere,
      ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨f, f.continuous⟩ →
      ∀ ε > 0, ∃ k, ∀ x, ST3.rho (H k x) (f x) < ε

/-- Acceptance predicates for finite buffered tests must be measurable;
the exhaustive countable search then has a measurable least index.
from: elementary countable measurable selection. -/
def MeasurableFirstSearch : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ok : Ω → ℕ → Prop),
    (∀ k, MeasurableSet {ω | ok ω k}) →
    (∀ ω, ∃ k, ok ω k) →
    Measurable (fun ω => firstAccept (ok ω)) ∧
    ∀ ω, ∃ k, firstAccept (ok ω) = some k ∧ ok ω k ∧ ∀ j < k, ¬ ok ω j

/-- U5.18d, pp.84–85: bounded error transfer, actual conditional geometry,
and an exhaustive measurable orientation-preserving search (repair R8).
from: U5_18b, P5_16, P5_17, L5_12, L5_14, E5_3, X_Disintegration. -/
def U5_18d : Prop := ConditionedErrorTransfer ∧ ActualGeometryDisintegration ∧
  PositiveHomeomorphismDensity ∧ MeasurableFirstSearch

end CriticalFK.S09
