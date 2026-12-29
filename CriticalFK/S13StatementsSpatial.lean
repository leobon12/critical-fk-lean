import CriticalFK.S13StatementsEmbedding
import CriticalFK.S12DefsObservations
import CriticalFK.S15DefsExtremal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.S13

/-- U7.4-envelope-cover, pp.127–128. Mesh smaller than a strict spatial margin
places every piece meeting the compact constraint inside the open allowance.
All-occurrence/star coverage is kept explicitly, with no vertex degree bound.
from: P5.16, D7.3, L7.4, L7.6, P7.9; deterministic cover geometry. -/
def U7_4_envelope_cover : Prop :=
  ∀ (X : Type) [MetricSpace X] (n : ℕ+) (c : S12.PieceCover n X)
    (K O : Set X) (δ : ℝ), 0 < δ →
    (∀ x ∈ K, ∀ y ∉ O, δ ≤ dist x y) → c.MeshBelow δ →
    (∀ i, (c.upper i ∩ K).Nonempty → c.upper i ⊆ O) ∧
    ∀ (image : ST1.Flag n → ST1.Triangle → Set X)
      (star : ST1.Flag n → Set (ST1.Flag n)) (protectedFlags : Set (ST1.Flag n)),
      c.AllLifts image →
      (∀ f ∈ protectedFlags, ∀ g ∈ star f, ∃ p, (image g p ∩ K).Nonempty) →
      c.StarComplete star protectedFlags O

/-- U7.4-envelope, pp.127–128. Two cofinal strict-margin alphabets on the SAME
raw paths determine both one-sided regularized profiles, including infinite costs.
All-lift incidence/ordered/winding transfer supplies the cofinality in the spatial
application; it is asserted separately in U7.4-envelope-actual below.
from: U7.4-envelope-cover, exact local gluings; order completeness of ENNReal. -/
def U7_4_envelope : Prop :=
  ∀ (W : ℕ → Type) (a b : S12.ObservationArray W),
    S12.CofinalArrays a b → S12.SameProfiles a b

/-- U7.4-envelope-actual, pp.127–128. Actual compatible local refinements and
primary alphabets are cofinal jointly on all countable buffered tests. This is
the substantive all-lift/whole-star geometric target, not an assumed structure
field. Universal endpoint constraints must encode EVERY endpoint occurrence.
from: P5.16, D7.3, L7.4, L7.6, P7.9, U7.4-envelope-cover. -/
def U7_4_envelope_actual {Ω : Type} [MeasurableSpace Ω] {W : ℕ → Type}
    (P : Measure Ω) (primary localized : Ω → S12.ObservationArray W) : Prop :=
  ∀ᵐ ω ∂P, S12.CofinalArrays (primary ω) (localized ω)

/-- U7.4-envelope-variational, pp.127–128. Both infimum cost and extremal
length reverse curve-family inclusion. Confinement permits densities supported
inside the retained region, keeping their values on all boundary curves.
from: S15 extremal-length definition; area/length restriction and monotonicity.
Repair: the region has finite positive area; this excludes an empty density
class, while empty curve families and infinite costs remain allowed. -/
def U7_4_envelope_variational : Prop :=
  (∀ (W : Type) (F G : Set W) (cost : W → ℝ≥0∞), F ⊆ G →
    (⨅ w ∈ G, cost w) ≤ ⨅ w ∈ F, cost w) ∧
  ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (area : Measure X) (F G : Set (S15.Curve X)),
    (F ⊆ G → S15.extremalLength area G ≤ S15.extremalLength area F) ∧
    ∀ V : Set X, MeasurableSet V → 0 < area V → area V < ∞ →
      (∀ γ ∈ F, Set.range γ ⊆ V) →
      S15.extremalLength area F =
        ⨆ (ρ : X → ℝ≥0∞) (_ : S15.AdmissibleDensity area ρ)
          (_ : ∀ x ∉ V, ρ x = 0),
          (⨅ γ ∈ F, S15.lineIntegral ρ γ) ^ 2 / S15.energy area ρ

/-- U7.4-envelope-Borel, pp.127–128. Countable regularization is Borel once
the encoded finite scalar readings are Borel; no uncountable variational
measurability is assumed. from: countable sup/inf measurability. -/
def U7_4_envelope_Borel : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (W : ℕ → Type)
    (a : Ω → S12.ObservationArray W),
    (∀ n q k, Measurable (fun ω => (a ω).value n q k)) →
    Measurable (fun ω => ((a ω).lowerProfile, (a ω).upperProfile))

/-- L7.20-readout, pp.127–128. The fixed primary profiles are recovered from
their own block's payload and known input using a Borel reader. Profiles include
every countably enumerated universal endpoint and variational test, encoded by
the actual S12 lower/upper observations, rather than a boundary quotient metric.
from: L7.4, L7.6, P7.9, U7.4-envelope, U7.4-embedded-compatible. -/
def L7_20_readout {Ω X U : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace U] {B : ℕ} {W : ℕ → Type}
    (P : Measure Ω) (input : Ω → X) (payload : Fin B → Ω → U)
    (primary : Fin B → Ω → S12.ObservationArray W)
    (reader : Fin B → X × U → (ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞)) : Prop :=
  (∀ b, Measurable (reader b)) ∧
  ∀ᵐ ω ∂P, ∀ b, reader b (input ω, payload b ω) =
    ((primary b ω).lowerProfile, (primary b ω).upperProfile)

/-- L7.20-product, pp.127–128. Full countable profile vectors have the product
of local reference pushforwards given embedded input, after neutral chart removal.
from: E7.2, L7.18, P7.19, L7.20-readout; kernel pushforward. -/
def L7_20_product {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {B : ℕ} {W : ℕ → Type} (P : Measure Ω) (input : Ω → X)
    (primary : Fin B → Ω → S12.ObservationArray W)
    (K : Fin B → Kernel X ((ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞)))
    [∀ b, IsMarkovKernel (K b)] : Prop :=
  P.map (fun ω => (input ω,
    fun b => ((primary b ω).lowerProfile, (primary b ω).upperProfile))) =
    (P.map input) ⊗ₘ F08.piKernel K

/-- L7.20, pp.127–128. Borel local recoverability, independence of all profiles
given X, and agreement with the matched reference kernels at the selected chart.
The separated private buffers and their strict margins are the setting supplied
by S12; proving the statements includes the actual cofinal coverage obligation.
from: L7.20-readout, L7.20-product, L7.18, P7.19, U7.4-envelope. -/
def L7_20 {Ω X C U : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace C] [MeasurableSpace U] {B : ℕ} {W : ℕ → Type}
    (P : Measure Ω) (input : Ω → X) (chart : Ω → C) (payload : Fin B → Ω → U)
    (primary : Fin B → Ω → S12.ObservationArray W)
    (reader : Fin B → X × U → (ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞))
    (reference : Fin B → Kernel (X × C) U)
    (K : Fin B → Kernel X ((ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞)))
    [∀ b, IsMarkovKernel (K b)] : Prop :=
  L7_20_readout P input payload primary reader ∧ L7_20_product P input primary K ∧
  ∀ᵐ ω ∂P, ∀ b, K b (input ω) =
    (reference b (input ω, chart ω)).map (fun u => reader b (input ω, u))

end CriticalFK.S13
