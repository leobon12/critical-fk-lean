import CriticalFK.I01DefsTrunks
import CriticalFK.I01StatementsMetric
import CriticalFK.S19StatementsAssembly

/-! The balanced recursion reads the original FK map and its once-sampled
direction tape. Probability statements therefore use finiteLaw. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Finite recursion realization, pp.173,178. from: DiskEncoding,
FiniteFanRealization,SegmentGeometryRealization,S08 slot surgery.
The continuity guards and truncated finite recursion must be justified. -/
def TrunkRealization : Prop := ∀ n, ∀ᵐ x ∂finiteLaw n,
  (rootBalancedCodes x).length = 2 ∧
  (∀ z ∈ sphereBalancedCodes x,
    Continuous (originalTrunkPoint x.1 z) ∧ (originalTrunk x.1 z).Padded) ∧
  (∀ z ∈ sphereBalancedCodes x, ∀ q ∈ balancedChildren z,
    q.1.nodes < z.1.nodes)

/-- Endpoint reader measurability, pp.177–180. from: TrunkRealization,
finite occurrence selection. Null measurability is used for quantified times. -/
def EndpointReadersMeasurable : Prop :=
  (∀ n, Measurable (sphereTrunks (n := n))) ∧
  (∀ n ε K M, NullMeasurableSet (trunkApproximation n ε K M) (finiteLaw n)) ∧
  (∀ n r ε, MeasurableSet (S19.EndpointFailure b n r ε))

/-- U10.10-trunks, p.178. from: U10_10_recurrence_real,U10_10_terminal,
P10_6,P10_9,TrunkRealization. Repaired seed-augmented owner specialization. -/
def U10_10_trunks : Prop :=
  (∃ β > 0, ∀ η > 0, ∃ C > 0, ∀ᶠ n in atTop,
    finiteLaw n {x | ∃ i : Fin (sphereTrunks x).length,
      ∃ u ∈ Icc 0 (sphereTrunks x)[i].lifetime,
      ∃ v ∈ Icc 0 (sphereTrunks x)[i].lifetime,
        C * b n * Real.exp (-β * (sphereTrunks x)[i].band) <
          S19.primalDistance x.1 ((trunkReader x.2 n).blue x.1 i u)
            ((trunkReader x.2 n).blue x.1 i v)} ≤ ENNReal.ofReal η) ∧
  (∀ K : ℕ, ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ᶠ n in atTop,
    finiteLaw n {x | ∃ i : Fin (sphereTrunks x).length,
      (sphereTrunks x)[i].band ≤ K ∧
      ∃ u ∈ Icc 0 (sphereTrunks x)[i].lifetime,
      ∃ v ∈ Icc 0 (sphereTrunks x)[i].lifetime, |u-v| ≤ r ∧
        ε * b n < S19.primalDistance x.1 ((trunkReader x.2 n).blue x.1 i u)
          ((trunkReader x.2 n).blue x.1 i v)} ≤ ENNReal.ofReal η)

/-- U10.10-approximation, p.178. from: L10_3,P10_6,L10_7,
U10_10_trunks. Every original vertex, including the central ring, is tested. -/
def U10_10_approximation : Prop :=
  ∀ η > 0, ∀ ε > 0, ∃ K M : ℕ, ∀ᶠ n in atTop,
    finiteLaw n (trunkApproximation n ε K M)ᶜ ≤ ENNReal.ofReal η

/-- U10.10-nonconstant, pp.178–179. from: L10_4,S09.P5_16,S09.P5_17,
S09.P5_18,P8_5,P9_9,U10_10_trunks. With probability near one no trunk of band at most K stays
for a time h in a set of diameter δ. Every size has its own event, as in U10_10_trunks: the paper
speaks of the limit law of jointly extracted trajectories, not of one null set for all
sample-dependent subsequences. -/
def U10_10_nonconstant : Prop :=
  ∀ K : ℕ, ∀ h > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
    finiteLaw n {x | ∃ i : Fin (sphereTrunks x).length,
      (sphereTrunks x)[i].band ≤ K ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a + h ≤ b ∧ b ≤ (sphereTrunks x)[i].lifetime ∧
        ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ST1.rho ((sphereTrunks x)[i].curve u)
          ((sphereTrunks x)[i].curve v) ≤ δ} ≤ ENNReal.ofReal η

/-- U10.10-circuits, p.179. from: P8_5,P9_9,S02.C2_15,S02.P2_16,
S15.P8_1. The finite exceptional set is the one used in jointExtraction. -/
def U10_10_circuits : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
      ST2.IsCriticalDG ξ D → ∀ c : ℝ≥0, 0 < c → LocallyRigid x ξ D c →
        S19.U10_10_circuits (jointExtraction x D c) x.law b

/-- U10.10-diameter, p.180. from: finite spatial chains.
This deterministic lemma is genuinely general. -/
def U10_10_diameter : Prop := S19.U10_10_diameter

end CriticalFK.I01
