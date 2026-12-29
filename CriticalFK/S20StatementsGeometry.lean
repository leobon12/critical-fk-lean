import CriticalFK.S20DefsPassageData
import Mathlib.Topology.Homotopy.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.S20

/-- U10.5.nearFar, pp.192–193. The closed near and far unions are nonempty,
compact, connected and disjoint under every specified contact rule. from:
D5_2, P5_3, L10_11, U10_4_record, L10_15, L5_5; X-CauchyLadder, X-RangePolarity.
Repair: the same-time one-nontrivial-linkage clause and accumulation points
are included; a mere countable union of compact children is insufficient. -/
def U10_5_nearFar {M Ω : Type} [MeasurableSpace M] [Countable M] [MeasurableSpace Ω]
    (G : SyntheticGeometry M Ω) : Prop :=
  ∀ᵐ ω ∂G.law.restrict G.strictBuffers,
    IsCompact (nearSet (G.pieces ω)) ∧ IsConnected (nearSet (G.pieces ω)) ∧
    IsCompact (farSet (G.pieces ω)) ∧ IsConnected (farSet (G.pieces ω)) ∧
    Disjoint (nearSet (G.pieces ω)) (farSet (G.pieces ω)) ∧
    G.nearPoint ω ∈ nearSet (G.pieces ω) ∧ G.farPoint ω ∈ farSet (G.pieces ω) ∧
    ∃ z ∈ nearSet (G.pieces ω),
      nearSet (G.pieces ω) ⊆ connectedComponentIn (farSet (G.pieces ω))ᶜ z

/-- U10.5.corridor, p.193. Buffered annuli or cropped crossarc ports yield
actual finite primal separators with pathwise finite B(P) cost. from:
U10_5_nearFar, P5_16, P9_9, T1_1, D9_1; X-PlaneSeparation, X-DGMetric,
X-DGTopology. It uses ordinary open-port following, never P10_10 endpoints. -/
def U10_5_corridor {M Ω : Type} [MeasurableSpace M] [Countable M] [MeasurableSpace Ω]
    (G : SyntheticGeometry M Ω) : Prop :=
  ∀ᵐ ω ∂G.law.restrict G.strictBuffers,
    IsOpen (G.corridor ω) ∧
    Disjoint (closure (G.corridor ω)) (nearSet (G.pieces ω) ∪ farSet (G.pieces ω)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let E := G.passage
      let m := G.realization n ω
      let C := G.separator n ω
      let w := (E.geometry m).candidates (E.certificateIndex C n m)
      S19.ValidSeparator (E.geometry m) w ∧
      w.realTrace ⊆ G.corridor ω ∧ nearSet (G.pieces ω) ⊆ w.side ∧
      Disjoint (farSet (G.pieces ω)) (closure w.side) ∧
      S19.separatorCost w ≤ K * E.costUnit (E.perimeterUnit n)

/-- U10.5.stars, p.193. A family of closed flags sharing a vertex has
diameter at most twice the flag mesh, independently of degree; fixed adjacent
enlargements have a fixed multiple of this bound. from: P5_16.
General metric statement, using extended diameter so unbounded sets cannot
masquerade as diameter zero. -/
def U10_5_stars : Prop :=
  (∀ {X I : Type} [PseudoMetricSpace X] (F : I → Set X) (x : X) (δ : ℝ),
    0 ≤ δ → (∀ i, x ∈ F i ∧ Metric.ediam (F i) ≤ ENNReal.ofReal δ) →
    Metric.ediam (⋃ i, F i) ≤ ENNReal.ofReal (2 * δ)) ∧
  (∀ {X : Type} [PseudoMetricSpace X] (m : ℕ) (F : Fin (m + 1) → Set X) (δ : ℝ),
    0 ≤ δ → (∀ i, Metric.ediam (F i) ≤ ENNReal.ofReal (2 * δ)) →
    (∀ i : Fin m, (F i.castSucc ∩ F i.succ).Nonempty) →
    Metric.ediam (⋃ i, F i) ≤ ENNReal.ofReal (2 * (m + 1) * δ))

/-- U10.5.pairings, pp.193–195. The retained occurrence chains close the
entire vertex rotations, preserve all real edges and side tests, and preclude
omitted visits in EVERY buffered completion. from: L10_11, U10_4_record,
U10_5_stars, E3_3, U10_5_nearFar, L5_14.
Closure is a conclusion; it is not assumed from spatial proximity. -/
def U10_5_pairings {M Ω : Type} [MeasurableSpace M] [Countable M] [MeasurableSpace Ω]
    (G : SyntheticGeometry M Ω) : Prop :=
  ∀ᵐ ω ∂G.law.restrict G.strictBuffers, ∀ᶠ n in atTop,
    let E := G.passage
    let R := E.read n (G.realization n ω)
    let C := G.separator n ω
    EncodedBy R C ∧ ∀ m ∈ E.completions n R,
      CertificateIn E C n m ∧ E.sideTrace C n m false = C.beforeSides ∧
      E.sideTrace C n m true = C.afterSides ∧ E.omittedVisits C n m = ∅

/-- U10.5.cap, pp.195–196. The capped comparison has degree +1 (expressed
as homotopy to the identity sphere map), unique homeomorphic inset lifts, an
annular loop homotopy, and odd retained side counts even at a pinched root.
from: P5_16, U10_5_corridor, U10_5_pairings, P5_3; X-PlaneSeparation.
Root sectors are separate occurrences; the artificial cap has zero primal cost. -/
def U10_5_cap {M Ω : Type} [MeasurableSpace M] [Countable M] [MeasurableSpace Ω]
    (G : SyntheticGeometry M Ω) : Prop :=
  ∀ᵐ ω ∂G.law.restrict G.strictBuffers,
    G.nearPoint ω ∈ G.mainOpen ω ∧ G.farPoint ω ∈ G.mainOpen ω ∧
    (∀ K : Set ST1.Sphere, IsCompact K → K ⊆ G.mainOpen ω →
      ∀ᶠ n in atTop, UniqueInsetLifts (G.capComparison n ω) K ∧
        Disjoint ((G.capComparison n ω) '' G.capTrace n ω) K) ∧
    ∀ᶠ n in atTop,
      ContinuousMap.Homotopic (G.capComparison n ω) (ContinuousMap.id ST1.Sphere) ∧
      (G.capComparison n ω) ⁻¹' {G.nearPoint ω} = {G.nearLift n ω} ∧
      (G.capComparison n ω) ⁻¹' {G.farPoint ω} = {G.farLift n ω} ∧
      (G.separator n ω).Odd ∧
      ∃ H : ContinuousMap.Homotopy
        ((G.capComparison n ω).comp (G.cappedLoop n ω)) (G.limitingLoop ω),
        (∀ t, H (t, 0) = H (t, 1)) ∧
        ∀ t u, H (t, u) ∈ G.corridor ω

/-- U10.5.transfer, pp.195–196. Exact rotations and odd local switches give
the SAME good-time witness in all completions, below the actual budget and
with reach inside the outer cuts. from: U10_5_pairings, U10_5_cap,
U10_3_scales, D10_8. The conditions describe one certificate, not assumed
global instances of preceding propositions. -/
def U10_5_transfer {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop,
    ∀ (R : BufferedRecord DiskPayload) (C : SeparatorCertificate),
      R ∈ E.regular n → EncodedBy R C → C.Odd →
      C.cost ≤ K * E.costUnit (E.perimeterUnit n) →
      (∀ m ∈ E.completions n R, CertificateIn E C n m ∧
        E.sideTrace C n m false = C.beforeSides ∧
        E.sideTrace C n m true = C.afterSides ∧ E.omittedVisits C n m = ∅) →
      ∀ m ∈ E.completions n R,
        S19.GoodWitness (E.geometry m) E.scales.exponents E.goodBuffers
          (E.costUnit (E.parameters n).pStar) (E.parameters n).T
          (E.parameters n).k (E.parameters n).N (E.omitted n m).center
          (E.certificateIndex C n m)

end CriticalFK.S20
