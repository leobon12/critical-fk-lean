import CriticalFK.S31Defs

/-! Parts E and F, with the extra bridges needed for the actual S01 selector.
All are unconditional obligations, not axioms or implications assuming one another. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S31

/-- E repair: unweighted additive masses vanish along the full joint filter.
from: D1_Ceilings, D3_KilledAdditive, localization. -/
def E0_JointAdditiveZero : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
  IsCompact K → K ⊆ Metric.ball z r → ∀ f : C(ℂ, ℝ), NonnegTest K f →
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => addMass p.1 p.2 f) criticalFilter (fun _ => 0)

/-- E: one measurable locally finite positive measure for all compact tests.
This is existence, not an assumption on an abstract chaos model.
from: C4_L2Cauchy, D1/D2, E0, S01.U2_1_Subcritical, D4,
completeness of convergence in probability, a countable dense family and Riesz.
Truth test: empty K and f=0 yield zero; γ=2 is included only in log-time limits. -/
def E1_Existence : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∃ M, DiskCandidate z r M

/-- E: signed derivative masses, with measurable approximants and limit.
from: E1_Existence, uniqueness in probability, the total definition diskChaos. -/
def E2_Derivative : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
  IsCompact K → K ⊆ Metric.ball z r → ∀ f : C(ℂ, ℝ), NonnegTest K f →
    (∀ T : ℝ, AEMeasurable (derivMass (U := S01.diskWindow z r) T f) (S01.diskLaw z r)) ∧
    AEMeasurable (fun h => ∫ x, f x ∂diskChaos z r h) (S01.diskLaw z r) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop
      (fun h => ∫ x, f x ∂diskChaos z r h)

/-- E: Seneta–Heyde normalization √(2/π), and additive zero, for the same measure.
from: C4_L2Cauchy, D2_BadMass, E1_Existence. -/
def E3_SH : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
  IsCompact K → K ⊆ Metric.ball z r → ∀ f : C(ℂ, ℝ), NonnegTest K f →
    (∀ T : ℝ, AEMeasurable (addMass (U := S01.diskWindow z r) 0 T f) (S01.diskLaw z r)) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T h => Real.sqrt T * addMass 0 T f h) atTop
      (fun h => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂diskChaos z r h) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T => addMass 0 T f) atTop (fun _ => 0)

/-- E: the full left-hand γ limit of the genuine subcritical qArea, with factor 2.
from: E1_Existence, D4_SubcriticalRemainder, S01.U2_1_Subcritical.
The order is: joint weighted limit first, fixed δ radius limit second,
then δ→0; no exchange of two unproved iterated limits. -/
def E4_NearCritical : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
  IsCompact K → K ⊆ Metric.ball z r → ∀ f : C(ℂ, ℝ), NonnegTest K f →
    (∀ γ ∈ Ioo (0 : ℝ) 2, AEMeasurable
      (fun h : Fld (S01.diskWindow z r) => (∫ x, f x ∂MoT.qArea γ h) / (2 * (2 - γ)))
        (S01.diskLaw z r)) ∧
    TendstoInMeasure (S01.diskLaw z r)
      (fun γ h => (∫ x, f x ∂MoT.qArea γ h) / (2 * (2 - γ))) (𝓝[<] (2 : ℝ))
      (fun h => ∫ x, f x ∂diskChaos z r h)

/-- E/F repaired fixed-b claim, including δ=0; no residual P(A_b^c).
from: E1_Existence, E0_JointAdditiveZero, B0_Weight, comparison with b'→∞. -/
def E5_WeightedJoint : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
  IsCompact K → K ⊆ Metric.ball z r → ∀ f : C(ℂ, ℝ), NonnegTest K f → ∀ b > 0,
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => yMass b p.1 p.2 f) criticalFilter
      (fun h => 2 * ∫ x, f x ∂diskChaos z r h)

/-- F: finite small-support tests, with total overlap ≤1, give the no-atom estimate.
from: C3_Domination, D2_BadMass, E2_Derivative; sum the bad parts before Markov.
The diagonal integral is taken at fixed n before n→∞ and b→∞. -/
def F0_CellControl : Prop :=
  ∀ (z : ℂ) (r : ℝ) (K : Set ℂ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ C > 0, ∃ H : ℝ → ℂ × ℂ → ℝ,
  ∀ n ≥ 2 * t₀ + 2, Integrable (H n) (pairVolume K) ∧ (∀ q, 0 ≤ H n q) ∧
  ∀ m : ℕ, ∀ f : Fin m → C(ℂ, ℝ),
    (∀ j, NonnegTest K (f j)) → (∀ x, ∑ j, f j x ≤ 1) →
    ∀ d > 0, (∀ j, ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j), ‖x - y‖ ≤ d) →
    ∀ η > 0,
      S01.diskLaw z r {h | h ∈ ceiling K t₀ b ∧
        ∃ j, 2 * η < ∫ x, f j x ∂diskChaos z r h} ≤
      ENNReal.ofReal (C * n ^ (-1 / 8 : ℝ) / η + C / η ^ 2 *
        ∫ q in {q : ℂ × ℂ | ‖q.1 - q.2‖ ≤ d}, H n q ∂pairVolume K)

/-- F: simultaneous absence of atoms at every point, not just each deterministic point.
from: F0_CellControl and a countable exhaustion. -/
def F1_NoAtoms : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r →
    ∀ᵐ h ∂S01.diskLaw z r, ∀ x : ℂ, diskChaos z r h {x} = 0

/-- F(i): the fully killed weighted mass has positive constant mean; an L2 part
and a uniformly small L1 part prevent loss of that mean to rare events.
from: B1_Harmonic, C3_Domination, D2_BadMass, E5_WeightedJoint. -/
def F2_PositiveProbability : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
  IsCompact K → K ⊆ Metric.ball z r → ∀ f : C(ℂ, ℝ),
  NonnegTest K f → (∃ x, 0 < f x) →
    0 < S01.diskLaw z r {h | 0 < ∫ x, f x ∂diskChaos z r h}

/-- F(ii), missing input made explicit: independent inner zero-boundary fields,
with positivity transferred to the parent measure. The full-field restrictions
are not asserted independent. The comparison includes the needed random
harmonic addition/locality argument.
from: GFF Markov decomposition, subcritical locality/Weyl, E4_NearCritical. -/
def F2_LocalComparison : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ m : ℕ, ∀ c : Fin m → ℂ, ∀ s : Fin m → ℝ,
  (∀ i, 0 < s i ∧ Metric.closedBall (c i) (s i) ⊆ Metric.ball z r) →
  (Pairwise (fun i j => Disjoint (Metric.ball (c i) (s i)) (Metric.ball (c j) (s j)))) →
  ∃ g : (i : Fin m) → Fld (S01.diskWindow z r) → Fld (S01.diskWindow (c i) (s i)),
    (∀ i, Measurable (g i) ∧ (S01.diskLaw z r).map (g i) = S01.diskLaw (c i) (s i)) ∧
    iIndepFun g (S01.diskLaw z r) ∧
    ∀ᵐ h ∂S01.diskLaw z r, ∀ i,
      0 < diskChaos (c i) (s i) (g i h) (Metric.ball (c i) (s i / 2)) →
      0 < diskChaos z r h (Metric.ball (c i) (s i))

/-- F(ii): scaling gives a uniform positive-probability seed in every disk.
The power is r^4 for radius-normalized critical area.
from: GFF scaling, E4_NearCritical, subcritical covariance. -/
def F2_Scaling : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r →
    (S01.diskLaw z r).map (fun h => diskChaos z r h (Metric.ball z (r / 2))) =
    (S01.diskLaw 0 1).map (fun h => ENNReal.ofReal (r ^ 4) *
      diskChaos 0 1 h (Metric.ball 0 (1 / 2)))

/-- F(ii): simultaneous positivity on all nonempty open subsets, on one event.
from: F2_PositiveProbability, F2_LocalComparison, F2_Scaling,
k disjoint disks, the bound (1-p)^k, and a countable open basis. -/
def F3_FullSupport : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ᵐ h ∂S01.diskLaw z r,
    ∀ V : Set ℂ, IsOpen V → V ⊆ Metric.ball z r → V.Nonempty → 0 < diskChaos z r h V

/-- Extra bridge: disk limits alone do not provide the whole-plane reference
subsequence used in the frozen definition of S01.criticalChaos.
from: E1_Existence, pinned local absolute continuity, constant-shift rule,
a diagonal almost-sure subsequence on a countable exhaustion. -/
def R0_ReferenceSelection : Prop := S01.ReferenceSubsequence S01.chaosSubsequence

/-- Extra bridge: identify the disk limit with the actual S01 selector and prove
its global measurability (a.e. equality alone gives only a.e. measurability).
from: R0_ReferenceSelection, local transfer, uniqueness of positive measure limits. -/
def R0_SelectorIdentification : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r →
    Measurable (S01.criticalChaos (U := S01.diskWindow z r)) ∧
    ∀ᵐ h ∂S01.diskLaw z r, diskChaos z r h = S01.criticalChaos h

/-- Exact remaining analytic bridge to S01: signed tests by f⁺−f⁻,
ε=exp(-T), tested normalized measure integrals, and approximation measurability.
from: A3_Masses, E1_Existence, E2/E3/E4, elementary changes of variables.
This does not assume any statement in the list as a premise. -/
def R1_SignedRadius : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r →
    S01.LocalWeakInProbability (S01.diskLaw z r) (𝓝[<] (2 : ℝ)) (S01.diskWindow z r)
      (fun γ h => S01.normalizedChaos γ h) (diskChaos z r) ∧
    ∀ f : C(ℂ, ℝ), S01.TestIn (S01.diskWindow z r) f →
      (∀ ε > 0, AEMeasurable (fun h : Fld (S01.diskWindow z r) => S01.derivativePair h ε f)
        (S01.diskLaw z r)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂S01.diskLaw z r,
        Integrable (fun x => f x * (2 * Real.log (1 / ε) - quantumCircle h x ε) *
          ε ^ 2 * Real.exp (2 * quantumCircle h x ε)) volume) ∧
      TendstoInMeasure (S01.diskLaw z r) (fun ε h => S01.derivativePair h ε f)
        (𝓝[>] (0 : ℝ)) (fun h => ∫ x, f x ∂diskChaos z r h) ∧
      TendstoInMeasure (S01.diskLaw z r)
        (fun ε h => Real.sqrt (Real.log (1 / ε)) * S01.additivePair h ε f)
        (𝓝[>] (0 : ℝ)) (fun h => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂diskChaos z r h) ∧
      TendstoInMeasure (S01.diskLaw z r) (fun ε h => S01.additivePair h ε f)
        (𝓝[>] (0 : ℝ)) (fun _ => 0)

end CriticalFK.S31
