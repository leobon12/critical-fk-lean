import CriticalFK.S02DefsSphere
import CriticalFK.S02StatementsScales

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- C2.15(a), pp.24–25: one event gives short winding-one detours at every
regular point. No deterministic Euclidean circle is asserted rectifiable.
from: L2_10, L2_13 (identity chart). -/
def C2_15_detours : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : Window) (h : Ω → Fld U), P02.LocallyAC U P h →
      ∀ᵐ ω ∂P, ∀ x : U, ∀ ε η : ℝ, 0 < ε → 0 < η →
        ∃ γ : C(unitInterval, U), WindsOne γ x ∧
          (∀ t, ‖(γ t : ℂ) - x‖ < ε) ∧
          P02.curveLength (localMetric ξ D U (h ω)) γ < ENNReal.ofReal η

/-- C2.15(b) measurability repair, p.25: joint field-and-location reads for
finitely sampled coordinate maps; separate fixed-map measurability is insufficient.
from: L2.8, L2_10, distributional coordinate calculus. -/
def C2_15_sample_measurable : Prop :=
  ∀ n : ℕ, IsProbabilityMeasure (stateAndFiniteMarks n) ∧
    (∀ᵐ sp ∂stateAndFiniteMarks n, Function.Injective (trackedPoint sp.2)) ∧
    ∀ t : Fin 3 → Fin (3 + n), Function.Injective t →
      AEMeasurable (fun sp : ST2.State × (Fin n → ST2.Sphere) =>
        ST2.recoordinate 2 sp.1.1 (sampledChart sp.2 t)) (stateAndFiniteMarks n)

/-- C2.15(b), p.25: all triples chosen from any prescribed finite collection of
fresh samples and original marks. Common regions avoid ALL tracked marks.
No arbitrary field-selected Möbius map is admitted.
from: L2.8, L2_10, P2_14, C2_15_sample_measurable. -/
def C2_15_sample_covariance : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ n : ℕ, ∀ᵐ sp ∂stateAndFiniteMarks n,
      ∀ a b : Fin 3 → Fin (3 + n), Function.Injective a → Function.Injective b →
      ∀ (U V : Window) (ψ : ℂ → ℂ), MoT.ConfOnto ψ V U →
      IsCompact (closure (U : Set ℂ)) → IsCompact (closure (V : Set ℂ)) →
      (sampledChart sp.2 a ∘ IGBlueprint.pt) '' closure (U : Set ℂ) ⊆
        (range (trackedPoint sp.2))ᶜ →
      (sampledChart sp.2 b ∘ IGBlueprint.pt) '' closure (V : Set ℂ) ⊆
        (range (trackedPoint sp.2))ᶜ →
      (∀ z ∈ (V : Set ℂ), sampledChart sp.2 a (IGBlueprint.pt (ψ z)) =
        sampledChart sp.2 b (IGBlueprint.pt z)) →
      ∀ (x y : V) (hx : ψ x ∈ (U : Set ℂ)) (hy : ψ y ∈ (U : Set ℂ)),
        localMetric ξ D V (restrictField V (ST2.localField 2
          (ST2.recoordinate 2 sp.1.1 (sampledChart sp.2 b)))) (x, y) =
        localMetric ξ D U (restrictField U (ST2.localField 2
          (ST2.recoordinate 2 sp.1.1 (sampledChart sp.2 a))))
          (⟨ψ x, hx⟩, ⟨ψ y, hy⟩)

/-- C2.15, pp.24–25: detours and finitely sampled chart transfer.
from: C2_15_detours, C2_15_sample_measurable, C2_15_sample_covariance. -/
def C2_15 : Prop := C2_15_detours ∧ C2_15_sample_measurable ∧ C2_15_sample_covariance

/-- U2.16-removal, p.25: general finite-point surgery, exact P03 contract.
No compactness or surface assumption is needed once separating loops are given.
from: C2_15, deterministic finite path surgery. -/
def U2_16_removal : Prop :=
  ∀ {X : Type} [MetricSpace X], LQGMetric.MetricGeometry.IsLengthSpace X →
    ∀ F : Set X, F.Finite → (∀ p ∈ F, P03.HasShortSeparatingLoops p) →
    ∀ x y : X, x ∉ F → y ∉ F →
      LQGMetric.MetricGeometry.internalEDist Fᶜ x y = edist x y

/-- P2.16 deterministic extension step, p.25: P03's repaired criterion.
Short loops alone are NOT an extension criterion: shrinking diameters and
separated ends come from the compatible second regular chart.
from: two-chart pasting, completion universal property; P03.compactification. -/
def CompactificationCriterion : Prop :=
  ∀ {Y S : Type} [MetricSpace Y] [MetricSpace S] [CompactSpace S]
    (j : Y → S), Topology.IsEmbedding j → DenseRange j →
    P03.ShrinkingDiameters j → P03.SeparatedEnds j →
    LQGMetric.MetricGeometry.IsLengthSpace Y →
    (∃ e : UniformSpace.Completion Y ≃ₜ S,
      ∀ y : Y, e (y : UniformSpace.Completion Y) = j y) ∧
    CompactSpace (UniformSpace.Completion Y) ∧
    LQGMetric.MetricGeometry.IsLengthSpace (UniformSpace.Completion Y)

/-- P2.16 metric bridge, p.25: the actual ST2 dgLocal chain and its canonical
selected completion. This also supplies the missing bridge from P02 versions.
from: P2.6, P2.9, L2_10, C2_15, U2_16_removal, CompactificationCriterion,
P03.measurable_reconstruction. -/
def P2_16_realization : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ST2.CompletedMetricRealization ST2.Pcrit D (ST2.criticalMetric D)

/-- P2.16 whole-sphere length and uniqueness, p.25: no extra completion points,
finite continuous extension unique even among all continuous distance codes.
from: P2_16_realization, P03.completion_length, density of punctured sphere. -/
def P2_16_unique_length : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (∀ x y : ST2.Sphere,
        ST2.internalDistance (ST2.criticalMetric D s.1) univ x y =
          ENNReal.ofReal (ST2.criticalMetric D s.1 (x, y))) ∧
      ∀ d : ST2.SphereDistance,
        (∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
          d (x, y) = ST2.criticalMetric D s.1 (x, y)) → d = ST2.criticalMetric D s.1

/-- P2.16, p.25: measurable canonical compact metric sphere, with fixed-chart
and fresh-area-chart covariance, retaining ST2's corrected relatively compact
chart condition. from: P2_16_realization, P2_16_unique_length. -/
def P2_16 : Prop := P2_16_realization ∧ P2_16_unique_length

/-- R2.17, pp.25–26: orbit-perfect measurable versions, with exceptional triple
tracked. The good set is invariant; the default outside it is explicitly zero.
No normalized-law invariance under arbitrary fixed Möbius changes is asserted.
from: P2.9, P2_14, P2_16, L2.8, X-Haar, essential-Dirac-value selection. -/
def R2_17 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ F : OrbitState → OrbitOutput, Measurable F ∧
      ∃ G : Set OrbitState, MeasurableSet G ∧ G ⊆ {x | OnMarkedOrbit x} ∧
        (∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), initialOrbitState s ∈ G ∧
          F (initialOrbitState s) = (ST2.criticalArea s.1, ST2.criticalMetric D s.1)) ∧
        (∀ x ∉ G, F x = (0, 0)) ∧
        ∀ f : ST2.Sphere ≃ₜ ST2.Sphere, ST2.IsMobius f →
          (∀ x, orbitAction f x ∈ G ↔ x ∈ G) ∧
          ∀ x ∈ G, F (orbitAction f x) = outputAction f (F x)

end CriticalFK.S02
