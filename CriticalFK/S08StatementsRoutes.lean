import CriticalFK.S08DefsCountable

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

/-- P5.11, pp.73–74: every finite compatible target family and finite tree
of fresh such families converges jointly to the SAME-field critical branches.
Countable observations are the consistent projections of one law. G8 repair:
new target policies use past birth records only; limiting labels are interior.
from: L5_10, L5_10a, L5_10b, P5_11a, S07.P5_7, S07.D5_2, X_MSWCPI,
U5_11_finite_induction, U5_11_coalescing, U5_11_countable. -/
def P5_11 : Prop :=
  FiniteRouteCoupling ∧ FiniteRouteTreeCoupling ∧ CountableRouteConsistency ∧
  (∀ k z, z ∈ F04.positiveQuadrant → ∀ q : Fin k → RealRequest, ValidRequests z q →
    realTargetTreeLaw (k + 1) z q = sameFieldFamilyLaw z q) ∧ ProjectiveCouplingPrinciple ∧
  CountableTargetCoupling ∧ CountableFreshCoupling

/-- P5.11a, p.74: a fixed positive interior height is swallowed by a STRICT
negative jump before T, and every compact earlier path/left-limit range
stays a positive distance above it. Includes independent random finite labels.
G8–G9 repair: no endpoint labels, no future-chosen ladder heights.
from: S07.L5_1, S07.D5_2, S07.P5_3, X_LevyBasic. -/
def P5_11a : Prop :=
  (∀ z ∈ F04.positiveQuadrant, ∀ a u, 0 < u → u < S07.coordinate a z →
    ∀ᵐ v ∂S07.cornerLaw z, StrictSwallow v a u) ∧
  (∀ z ∈ F04.positiveQuadrant, ∀ n : ℕ,
    ∀ labelLaw : Measure (Fin n → S07.Side × ℝ), IsProbabilityMeasure labelLaw →
      (∀ᵐ labels ∂labelLaw, ∀ i, 0 < (labels i).2 ∧
        (labels i).2 < S07.coordinate (labels i).1 z) →
      ∀ᵐ x ∂(S07.cornerLaw z).prod labelLaw, ∀ i,
        StrictSwallow x.1 (x.2 i).1 (x.2 i).2) ∧
  StrictForkTransmission

/-- The finite induction is a separate proof obligation, not hidden in a
Skorokhod citation. Same-fork requests are grouped in `targetTreeLaw`; only
fresh components use product kernels. The last equality identifies the target
law with actual branches in one auxiliary field, rather than an abstract walk.
from: L5_10, L5_10a, L5_10b, P5_11a, S07.P5_7, U5_11_coalescing. -/
def U5_11_finite_induction : Prop :=
  TwoTargetCoupling ∧ FiniteRouteCoupling ∧ FiniteRouteTreeCoupling ∧
  (∀ z ∈ F04.positiveQuadrant, ∀ a u, 0 < u →
    u < S07.coordinate (continuumSide a) z →
    continuumTwoTargetLaw z a u = sameFieldTwoTargetLaw z a u) ∧
  ∀ k z, z ∈ F04.positiveQuadrant → ∀ q : Fin k → RealRequest, ValidRequests z q →
    realTargetTreeLaw (k + 1) z q = sameFieldFamilyLaw z q

/-- Coalescing labels are not forced to make a macroscopic fork. This is the
endpoint repair needed when distinct discrete targets have one limiting label.
Only preterminal records converge; the last unseen suffix may differ.
from: S07.P5_7 target consistency, P5_11a, L5_10. -/
def U5_11_coalescing : Prop :=
  ∀ P b z, ConvergingStarts P b z → ∀ (a : F14.Side) (h : ℕ → ℕ),
    (∀ n, h n < (b n).get a) →
    Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 0) →
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → PeelingSequence × PeelingSequence) × S07.CornerPath),
      IsProbabilityMeasure μ ∧
      (∀ n, μ.map (fun x => x.1 n) = discreteTwoTargetLaw (b (ι n)) a (h (ι n))) ∧
      μ.map Prod.snd = S07.cornerLaw z ∧
      ∀ᵐ x ∂μ,
        MarkedPreterminal (P ∘ ι) (b ∘ ι) (fun n => (x.1 n).1) x.2 ∧
        MarkedPreterminal (P ∘ ι)
          (fun n => redirectStart (b (ι n)) a (h (ι n)))
          (fun n => (x.1 n).2) x.2

/-- Projective consistency includes common-source geometry in one field;
this statement does not sample independent routes in one disk.
from: S07.P5_7, X_MSWCPI, kernel measurability. -/
def U5_11_projective : Prop := CountableRouteConsistency ∧ ProjectiveCouplingPrinciple

/-- The symmetric Cauchy ladder assertion needed by the strict crossing proof.
It concerns the CLOSED descending range, hence also excludes left-limit hits.
from: symmetric alpha=1 Wiener–Hopf / first-passage theorem, scaling. -/
def U5_11_ladder : Prop :=
  ∀ a : S07.Side, ∀ u : ℝ, 0 < u →
    ∀ᵐ w ∂S07.rawCauchyLaw,
      u ∉ closure {h : ℝ | ∃ t : ℝ≥0,
        h = -sInf (Set.range (fun s : Set.Icc (0 : ℝ≥0) t => S07.coordinate a (w.val s)))}

end CriticalFK.S08
