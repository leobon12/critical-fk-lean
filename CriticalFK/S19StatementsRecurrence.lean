import CriticalFK.S19StatementsGeometry
import CriticalFK.S19DefsCircuits

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19

/-- U10.10-intersections, p.177. Interleaving component intervals force a
REAL primal vertex contact; caps cannot be used as uncharged graph paths.
Pairwise collar redraws must preserve the side on the physical disk. This is
the actual-geometry obligation, not an assertion for arbitrary planar pictures.
Two ports can meet at the two ends of one primal edge, hence distance at most
one. from: D10_8, L10_7; X-Jordan. -/
def U10_10_intersections (E : SegmentExperiment) : Prop :=
  ∀ p x e c scale T k N t₁ t₂ j₁ j₂ l₁ r₁ l₂ r₂,
    let g := E.geometry p x
    GoodWitness g e c scale T k N t₁ j₁ →
    GoodWitness g e c scale T k N t₂ j₂ →
    ComponentInterval g j₁ t₁ l₁ r₁ → ComponentInterval g j₂ t₂ l₂ r₂ →
    l₁ < l₂ → l₂ < r₁ → r₁ < r₂ →
    ∃ u ∈ (g.candidates j₁).vertices, ∃ v ∈ (g.candidates j₂).vertices,
      g.distance u v ≤ 1

/-- U10.10-recurrence, p.178. Incidence cost L is INSIDE the exponential
number of joins. Floors and fixed width losses are recorded by J; the geometry
is tested at each sample, never conditioned on completed ancestral successes.
from: U10_10_intersections, P10_9, U10_8_parameters, L10_7. -/
def U10_10_recurrence (E : SegmentExperiment) : Prop :=
  ∀ e c, e.Admissible E.xi → c.Admissible → ∃ C > 0, ∃ J N₀ : ℕ,
    ∀ p x scale L k N, 0 < scale → 1 ≤ L → N₀ ≤ N →
    JoinReader (E.geometry p x) L →
    BadTimeSuccess (E.geometry p x) e c scale (F14.segmentBudget p) k N →
    Recurrence e C J scale L k N
      (joiningModulus (E.geometry p x) (F14.segmentBudget p))

/-- U10.10-terminal, p.178. GENERAL arithmetic terminal estimate.
log n is explicitly at most D log P. The terminal and full incidence ratios
are uniformly o(1), rather than only pointwise at a selected level.
from: E9_13, U10_8_parameters, U10_10_recurrence, L10_7. -/
def U10_10_terminal : Prop :=
  ∀ e ξ, e.Admissible ξ → ∀ c D : ℝ, 0 < c → 0 < D → ∀ ε > 0,
    ∃ P₀ > 1, ∀ P ≥ P₀, ∀ scale L : ℝ,
      c * P ^ e.sigma ≤ scale → 0 ≤ L → L ≤ D * Real.log P →
      ∀ p k N : ℕ, InPerimeterBand P k p →
        (k + N : ℝ) ≤ (1 - e.delta / 2) * Real.log P →
        L * Real.exp ((e.b - 1) * N) / proposedBound e scale k N < ε ∧
        ((1 - e.delta) * Real.log P ≤ (k + N : ℝ) →
          (1 + timeWidth (F14.segmentBudget p) N) * L / proposedBound e scale k N < ε)

/-- U10.10-trunks, p.178. Uniform whole-trunk band decay and chronological
joining-distance equicontinuity for bounded bands. R is the actual finite
recursion reader; b is S18's scale at S03.B, not a new length normalization.
from: U10_10_recurrence, U10_10_terminal, P10_6, P10_9. -/
def U10_10_trunks (R : (n : ℕ) → TrunkReader n) (b : ℕ → ℝ) : Prop :=
  TrunkBounds R b ∧ TrunkEquicontinuity R b

/-- U10.10-approximation, p.178. A tight finite family suffices for ALL
original vertices at arbitrarily small normalized graph cost, including sites
on the central ring. The connecting path may make a spatial detour.
from: L10_3, P10_6, L10_7, U10_10_trunks. -/
def U10_10_approximation (R : (n : ℕ) → TrunkReader n) (b : ℕ → ℝ) : Prop :=
  ∀ η > 0, ∀ ε > 0, ∃ K M : ℕ, ∀ᶠ n in atTop,
    ST1.sampleMeasure (size n) (ApproximationEvent (R n) (b n) ε K M)ᶜ ≤ ENNReal.ofReal η

/-- U10.10-nonconstant, pp.178–179. Simultaneously every macroscopic
chronological subsequential limit is nonconstant on each positive interval
BEFORE its true stopping time. The quantifiers are inside one a.e. event.
from: L10_4, L5_10, L3_5, E3_7, P5_16, P5_17, P5_18, P8_5, P9_9,
U10_10_trunks; X-KW-CLE, X-SW-CLE. -/
def U10_10_nonconstant {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) (R : (n : ℕ) → TrunkReader n) : Prop :=
  ∀ᵐ ω ∂ μ, ∀ (r : ℕ → ℕ), StrictMono r →
    ∀ i : (n : ℕ) → Fin ((R (J.index (r n))).trunks (J.sample (r n) ω)).length,
      (∃ K : ℕ, ∀ n, ((R (J.index (r n))).trunks (J.sample (r n) ω))[i n].band ≤ K) →
      ∀ t : Trunk, 0 < t.lifetime →
        TrunkConverges (fun n => ((R (J.index (r n))).trunks (J.sample (r n) ω))[i n]) t →
        t.Nonconstant

end CriticalFK.S19
