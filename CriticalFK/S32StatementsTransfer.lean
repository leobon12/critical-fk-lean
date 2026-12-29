import CriticalFK.S32Defs
import CriticalFK.S01StatementsTransfer

/-! Boundary/reference bridges not supplied by the planar analytic packet.
These are closed propositions, not assumed theorems. In particular neither
boundary subcritical identification nor common selection is silently imported
from a statement about area. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.S32

/-- R/preparation: the reference half-disk is read through its even extension
on the full disk. This is a version/restriction bridge, not a second A1–A3.
from: reflection of circle test measures, the total circle version of S31.A3,
measurable evenFld and the mixed GFF construction. -/
def R_Preparation : Prop :=
  ∀ z r : ℝ, 0 < r →
    Measurable (S03F1.evenFld (ballW z r) : Fld (ballW z r) → Fld (ballW z r)) ∧
    Measurable (S03F1.evenFld (halfBallW z r) : Fld (ballW z r) → Fld (halfBallW z r)) ∧
    LocGFFEdge (halfBallW z r) (edgeInterval z r) (S04.mixedLaw z r) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ edgeInterval z r →
      ∃ t₀ : ℝ, Admissible z r K t₀ ∧
      ∀ᵐ Z ∂S01.diskLaw z r, ∀ x ∈ K, ∀ T ≥ t₀,
        S31.circle (S03F1.evenFld (ballW z r) Z) (x : ℂ) T =
          criticalExponent * circle Z x T

/-- R/subcritical: radius-normalized line chaos equals actual edgeLen; the
parameter is alpha for Z and gamma=√2 alpha for its even extension.
from: R_Preparation, MoT.S03A1B.length_circle/fields_edge and full-radius
subcritical approximation. S01.U2_1_Subcritical alone concerns area.
Truth test: no division at alpha=√2, no change to Wick-normalized chaos. -/
def R_Subcritical : Prop :=
  ∀ z r : ℝ, 0 < r → ∀ α ∈ Ioo (0 : ℝ) criticalExponent,
    Measurable (rawChaos α z r) ∧
    (∀ᵐ h ∂S01.diskLaw z r, S04.LocalFiniteOn (edgeInterval z r) (rawChaos α z r h)) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ edgeInterval z r →
    ∀ f : C(ℝ, ℝ), NonnegTest K f →
      TendstoInMeasure (S01.diskLaw z r)
        (fun T => mass f (exponential α T)) atTop
        (fun h => ∫ x, f x ∂rawChaos α z r h)

/-- R0: the canonical `S04.boundaryCritical` (vague limit along ONE deterministic
subsequence of `S01.nearParameter`, selected under the even part of the whole-plane
field, `S04.BoundaryReferenceSubsequence`) is a Borel version for ALL laws in the edge
class. This contains the existence of the reference subsequence.
from: E1_Existence, R_Subcritical, local mixed-field comparison, continuous
Weyl addition, countable reference patches, measurable local vague selection. -/
def R0_ReferenceSelection : Prop :=
  ∀ (U : Window) (I : Set ℝ), FlatEdge U I →
    S04.LimitSpec I (LocGFFEdge U I) (fun γ => S04.boundaryBelow γ I)
      (S04.boundaryCritical U I)

/-- R0: identify the frozen S04 selector on the reference law, including the
conversion from the line derivative D' to boundary units √2 D'.
from: R0_ReferenceSelection, R_Preparation, E4_NearCritical,
uniqueness of local positive limits and gamma=√2 alpha. -/
def R0_SelectorIdentification : Prop :=
  ∀ z r : ℝ, 0 < r → ∀ᵐ Z ∂S01.diskLaw z r,
    S04.boundaryCritical (halfBallW z r) (edgeInterval z r)
      (S03F1.evenFld (halfBallW z r) Z) = boundaryReference z r Z

/-- R1: signed tests, full positive-radius filter and the constant ONE after
conversion to boundary units. The finite derivative remains a signed integral.
from: C0_Masses, E1/E2/E3/E4, R_Preparation, positive/negative test parts,
T=log(1/epsilon), gamma=√2 alpha and 2-gamma=√2(√2-alpha).
The derivative limit below is √2 D', expressed by boundaryReference. -/
def R1_SignedRadius : Prop :=
  ∀ z r : ℝ, 0 < r →
    S04.LocalMeasureProbability (S01.diskLaw z r) (edgeInterval z r) (𝓝[<] (2 : ℝ))
      (fun γ Z => S04.boundaryBelow γ (edgeInterval z r)
        (S03F1.evenFld (halfBallW z r) Z)) (boundaryReference z r) ∧
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ edgeInterval z r →
      (∀ ε > 0, AEMeasurable
        (fun Z : Fld (ballW z r) => S04.boundaryDerivativePair
          (S03F1.evenFld (ballW z r) Z) ε f) (S01.diskLaw z r)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ Z ∂S01.diskLaw z r,
        Integrable (fun x => f x * (2 * Real.log (1/ε) -
          quantumCircle (S03F1.evenFld (ballW z r) Z) (x : ℂ) ε) * ε *
          Real.exp (quantumCircle (S03F1.evenFld (ballW z r) Z) (x : ℂ) ε)) volume) ∧
      S04.InProbability (S01.diskLaw z r) (𝓝[>] (0 : ℝ))
        (fun ε Z => S04.boundaryDerivativePair (S03F1.evenFld (ballW z r) Z) ε f)
        (fun Z => ∫ x, f x ∂boundaryReference z r Z) ∧
      S04.InProbability (S01.diskLaw z r) (𝓝[>] (0 : ℝ))
        (fun ε Z => Real.sqrt (Real.log (1/ε)) *
          mass f (exponential criticalExponent (Real.log (1/ε))) Z)
        (fun Z => Real.sqrt (2 / Real.pi) * ∫ x, f x ∂diskChaos z r Z) ∧
      S04.InProbability (S01.diskLaw z r) (𝓝[>] (0 : ℝ))
        (fun ε Z => mass f (exponential criticalExponent (Real.log (1/ε))) Z) (fun _ => 0)

/-- R2: local absolute-continuity and continuous-addition transfer of the F
properties to ANY common version with the given limit specification.
from: F1_NoAtoms, F3_FullSupport, R1_SignedRadius, R0_ReferenceSelection,
DomMixed localization, subcritical Weyl addition and uniqueness of local limits.
This quantifies over versions; it does not assume the desired properties. -/
def R2_LocalProperties : Prop :=
  ∀ (U : Window) (I : Set ℝ), FlatEdge U I → ∀ N : Fld U → Measure ℝ,
    S04.LimitSpec I (LocGFFEdge U I) (fun γ => S04.boundaryBelow γ I) N →
    ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFFEdge U I P →
      ∀ᵐ h ∂P, (∀ x, N h {x} = 0) ∧
        ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ I → 0 < N h O

/-- R2/interior: the unchanged canonical area limits on the LARGER MoT class.
from: S01.E2_1, S01.U2_1_SHZero, subcritical continuous Weyl addition,
local mass tightness, continuous-circle approximation and DomGFF localization.
This bridge is additional to S01.L2_2: LocGFF is not S01.LocalAC, since its
continuous correction may depend on the field. No new planar measure is defined. -/
def R2_InteriorTransfer : Prop :=
  ∀ (U : Window) (P : Measure (Fld U)), IsProbabilityMeasure P → LocGFF U P →
    S01.CriticalLimits U P

/-- R3/Weyl: at each subcritical parameter one event works for EVERY continuous
addition up to the edge. Dependence on the field is therefore allowed.
from: MoT.S03A2.edge_weyl, MoT.S03A9A.edge_add and the normalized edge definition.
No assertion that arbitrary dependent additions preserve pinned AC is made. -/
def R3_SubcriticalWeyl : Prop :=
  ∀ (U : Window) (I : Set ℝ), FlatEdge U I → ∀ γ ∈ Ioo (0 : ℝ) 2,
    Measurable (S04.boundaryBelow γ I (U := U)) ∧
    ∀ P : Measure (Fld U), IsProbabilityMeasure P → LocGFFEdge U I P →
      ∀ᵐ h ∂P, ∀ F : ℂ → ℝ, ContinuousOn F (points U ∪ onLine I) →
        S04.boundaryBelow γ I (h + regular U F) =
          (S04.boundaryBelow γ I h).withDensity
            (fun x => ENNReal.ofReal (Real.exp (γ / 2 * F (x : ℂ))))

/-- R3/weights: positive local measure convergence under random continuous
weights, with no independence or moment assumption. This is the dimension-one
analogue of the multiplication component of S01.U2_1_Shift.
from: LimitSpec test convergence, local mass tightness, subsequences and uniform
approximation on compact real intervals. Measurability comes from R3_SubcriticalWeyl.
The factor gamma/2 tends to ONE, so the limiting weight is exp(v). -/
def R3_ContinuousWeights : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (U : Window) (I : Set ℝ) (H : Ω → Fld U) (u : ℝ → Ω → ℂ → ℝ)
    (v : Ω → ℂ → ℝ) (N : Fld U → Measure ℝ),
    FlatEdge U I → Measurable H → LocGFFEdge U I (P.map H) →
    S04.LimitSpec I (LocGFFEdge U I) (fun γ => S04.boundaryBelow γ I) N →
    Measurable (fun p : ℝ × Ω × ℂ => u p.1 p.2.1 p.2.2) →
    Measurable (fun p : Ω × ℂ => v p.1 p.2) →
    (∀ᵐ ω ∂P, ContinuousOn (v ω) (points U ∪ onLine I) ∧
      ∀ γ ∈ Ioo (0 : ℝ) 2, ContinuousOn (u γ ω) (points U ∪ onLine I)) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ points U ∪ onLine I →
      S04.InProbability P (𝓝[<] (2 : ℝ))
        (fun γ ω => S04.compactSup K (fun z => u γ ω z - v ω z)) (fun _ => 0)) →
    S04.LocalMeasureProbability P I (𝓝[<] (2 : ℝ))
      (fun γ ω => (S04.boundaryBelow γ I (H ω)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (γ / 2 * u γ ω (x : ℂ)))))
      (fun ω => (N (H ω)).withDensity (fun x => ENNReal.ofReal (Real.exp (v ω (x : ℂ)))))

end CriticalFK.S32
