import CriticalFK.S32Defs

/-! Parts E and F for the unscaled line derivative measure D'.
Its conversion to the S04 boundary units is isolated in part R. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S32

/-- E repair: unweighted additive masses vanish along the full joint filter.
from: D1_Ceilings, D3_KilledAdditive, localization. -/
def E0_JointAdditiveZero : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ K : Set ℝ,
  IsCompact K → K ⊆ edgeInterval z r → ∀ f : C(ℝ, ℝ), NonnegTest K f →
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => addMass p.1 p.2 f) criticalFilter (fun _ => 0)

/-- E: one measurable locally finite positive measure for all compact tests.
This is existence, not an assumption on an abstract chaos model.
from: C4_L2Cauchy, D1/D2, E0, R_Subcritical, D4,
completeness of convergence in probability, a countable dense family and Riesz.
Truth test: empty K and f=0 yield zero; α=√2 is included only in log-time limits. -/
def E1_Existence : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∃ M, DiskCandidate z r M

/-- E: signed derivative masses, with measurable approximants and limit.
from: E1_Existence, uniqueness in probability, the total definition diskChaos. -/
def E2_Derivative : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ K : Set ℝ,
  IsCompact K → K ⊆ edgeInterval z r → ∀ f : C(ℝ, ℝ), NonnegTest K f →
    (∀ T : ℝ, AEMeasurable (derivMass (U := S01.diskWindow z r) T f) (S01.diskLaw z r)) ∧
    AEMeasurable (fun h => ∫ x, f x ∂diskChaos z r h) (S01.diskLaw z r) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop
      (fun h => ∫ x, f x ∂diskChaos z r h)

/-- E: Seneta–Heyde normalization √(2/π), and additive zero, for the same measure.
from: C4_L2Cauchy, D2_BadMass, E1_Existence. -/
def E3_SH : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ K : Set ℝ,
  IsCompact K → K ⊆ edgeInterval z r → ∀ f : C(ℝ, ℝ), NonnegTest K f →
    (∀ T : ℝ, AEMeasurable (addMass (U := S01.diskWindow z r) 0 T f) (S01.diskLaw z r)) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T h => Real.sqrt T * addMass 0 T f h) atTop
      (fun h => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂diskChaos z r h) ∧
    TendstoInMeasure (S01.diskLaw z r) (fun T => addMass 0 T f) atTop (fun _ => 0)

/-- E: the full left-hand α limit of the genuine subcritical line chaos, with factor 2.
from: E1_Existence, D4_SubcriticalRemainder, R_Subcritical.
The order is: joint weighted limit first, fixed δ radius limit second,
then δ→0; no exchange of two unproved iterated limits. -/
def E4_NearCritical : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ K : Set ℝ,
  IsCompact K → K ⊆ edgeInterval z r → ∀ f : C(ℝ, ℝ), NonnegTest K f →
    (∀ γ ∈ Ioo (0 : ℝ) criticalExponent, AEMeasurable
      (fun h : Fld (S01.diskWindow z r) => (∫ x, f x ∂rawChaos γ z r h) / (2 * (criticalExponent - γ)))
        (S01.diskLaw z r)) ∧
    TendstoInMeasure (S01.diskLaw z r)
      (fun γ h => (∫ x, f x ∂rawChaos γ z r h) / (2 * (criticalExponent - γ))) (𝓝[<] criticalExponent)
      (fun h => ∫ x, f x ∂diskChaos z r h)

/-- E/F repaired fixed-b claim, including δ=0; no residual P(A_b^c).
from: E1_Existence, E0_JointAdditiveZero, S31.B0_Weight, comparison with b'→∞. -/
def E5_WeightedJoint : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ K : Set ℝ,
  IsCompact K → K ⊆ edgeInterval z r → ∀ f : C(ℝ, ℝ), NonnegTest K f → ∀ b > 0,
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => yMass b p.1 p.2 f) criticalFilter
      (fun h => 2 * ∫ x, f x ∂diskChaos z r h)

/-- F: finite small-support tests, with total overlap ≤1, give the no-atom estimate.
from: C3_Domination, D2_BadMass, E2_Derivative; sum the bad parts before Markov.
The diagonal integral is taken at fixed n before n→∞ and b→∞. -/
def F0_CellControl : Prop :=
  ∀ (z : ℝ) (r : ℝ) (K : Set ℝ) (t₀ : ℝ), Admissible z r K t₀ →
  ∀ b > 0, ∃ C > 0, ∃ H : ℝ → ℝ × ℝ → ℝ,
  ∀ n ≥ 2 * t₀ + 2, Integrable (H n) (pairVolume K) ∧ (∀ q, 0 ≤ H n q) ∧
  ∀ m : ℕ, ∀ f : Fin m → C(ℝ, ℝ),
    (∀ j, NonnegTest K (f j)) → (∀ x, ∑ j, f j x ≤ 1) →
    ∀ d > 0, (∀ j, ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j), ‖x - y‖ ≤ d) →
    ∀ η > 0,
      S01.diskLaw z r {h | h ∈ ceiling K t₀ b ∧
        ∃ j, 2 * η < ∫ x, f j x ∂diskChaos z r h} ≤
      ENNReal.ofReal (C * n ^ (-1 / 8 : ℝ) / η + C / η ^ 2 *
        ∫ q in {q : ℝ × ℝ | ‖q.1 - q.2‖ ≤ d}, H n q ∂pairVolume K)

/-- F: simultaneous absence of atoms at every point, not just each deterministic point.
from: F0_CellControl and a countable exhaustion. -/
def F1_NoAtoms : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r →
    ∀ᵐ h ∂S01.diskLaw z r, ∀ x : ℝ, diskChaos z r h {x} = 0

/-- F(i): the fully killed weighted mass has positive constant mean; an L2 part
and a uniformly small L1 part prevent loss of that mean to rare events.
from: S31.B1_Harmonic, C3_Domination, D2_BadMass, E5_WeightedJoint. -/
def F2_PositiveProbability : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ K : Set ℝ,
  IsCompact K → K ⊆ edgeInterval z r → ∀ f : C(ℝ, ℝ),
  NonnegTest K f → (∃ x, 0 < f x) →
    0 < S01.diskLaw z r {h | 0 < ∫ x, f x ∂diskChaos z r h}

/-- F(ii), missing input made explicit: independent inner zero-boundary fields,
with positivity transferred to the parent measure. The full-field restrictions
are not asserted independent. The comparison includes the needed random
harmonic addition/locality argument.
from: the full-disk GFF Markov decomposition on real-centered disks,
R_Subcritical, boundary subcritical locality/Weyl, E4_NearCritical.
Disjoint real diameter intervals imply disjoint full disks; reflection preserves
these disks. No independence of full-field restrictions is asserted. -/
def F2_LocalComparison : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ m : ℕ, ∀ c : Fin m → ℝ, ∀ s : Fin m → ℝ,
  (∀ i, 0 < s i ∧ Metric.closedBall (c i) (s i) ⊆ edgeInterval z r) →
  (Pairwise (fun i j => Disjoint (edgeInterval (c i) (s i)) (edgeInterval (c j) (s j)))) →
  ∃ g : (i : Fin m) → Fld (S01.diskWindow z r) → Fld (S01.diskWindow (c i) (s i)),
    (∀ i, Measurable (g i) ∧ (S01.diskLaw z r).map (g i) = S01.diskLaw (c i) (s i)) ∧
    iIndepFun g (S01.diskLaw z r) ∧
    ∀ᵐ h ∂S01.diskLaw z r, ∀ i,
      0 < diskChaos (c i) (s i) (g i h) (edgeInterval (c i) (s i / 2)) →
      0 < diskChaos z r h (edgeInterval (c i) (s i))

/-- F(ii): scaling gives a uniform positive-probability seed in every disk.
The power is r^2 for radius-normalized critical line measure.
from: GFF scaling, E4_NearCritical, boundary subcritical covariance.
One-dimensional Jacobian r and radius factor r^(α²/2) give r² at α=√2;
the log(r) additive derivative term vanishes by E3_SH. -/
def F2_Scaling : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r →
    (S01.diskLaw z r).map (fun h => diskChaos z r h (edgeInterval z (r / 2))) =
    (S01.diskLaw 0 1).map (fun h => ENNReal.ofReal (r ^ 2) *
      diskChaos 0 1 h (edgeInterval 0 (1 / 2)))

/-- F(ii): simultaneous positivity on all nonempty open subsets, on one event.
from: F2_PositiveProbability, F2_LocalComparison, F2_Scaling,
k disjoint disks, the bound (1-p)^k, and a countable open basis. -/
def F3_FullSupport : Prop :=
  ∀ (z : ℝ) (r : ℝ), 0 < r → ∀ᵐ h ∂S01.diskLaw z r,
    ∀ V : Set ℝ, IsOpen V → V ⊆ edgeInterval z r → V.Nonempty → 0 < diskChaos z r h V

end CriticalFK.S32
