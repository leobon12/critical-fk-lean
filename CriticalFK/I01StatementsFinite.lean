import CriticalFK.I01DefsDisk
import CriticalFK.I01DefsObservations
import CriticalFK.S19StatementsAnalytic1

/-! Finite realization obligations. Total selectors acquire their intended
meaning only after these statements have been proved. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- E1.1--E1.2 and decorated finite product, pp.3,98--109. from:
ST1 finite normalization, independent product construction. -/
def FiniteProbability : Prop := ∀ n, IsProbabilityMeasure (finiteLaw n)

/-- Exact Tutte map, pp.31--37. from: S03's permutation bijection. -/
def TutteRealization : Prop :=
  ∀ n (x : FiniteSample n), ∃ T, tutte x = some T

/-- Exact disk code, pp.34--35,92--93,173. from: bridge/face occurrence
surgery, S03 disk characterization, S08 peeling. This adds full incidences to
S19's count-only realization contract. All directions are retained. -/
def DiskEncoding : Prop :=
  (∀ p (D : S03.Disk p) coins, Encodes D coins (diskCode D coins)) ∧
  (∀ c, c.WellFormed → ∃! D : S08.Filling, Represents c D) ∧
  (∀ c D, Represents c D → c.perimeter = D.1 ∧
    c.volume = S03.diskVolume D.2 ∧ (S19.ringSides c).length = S03.diskLoops D.2)

/-- D10.2, p.173. from: DiskEncoding, S08 exact peeling kernel,
F14 balanced reconstruction. The specified experiment is no longer existential. -/
def D10_2 : Prop := ∀ p, S19.RealizesBalancedDisk p (diskRealization p)

/-- Palm normalization, pp.37,142,157. from: S03.E3_1a, S03.E3_1b, finite link count,
critical disk partition bounds and positive two-sided mark mass. -/
def OrdinaryProbability : Prop :=
  ∀ P : ℝ, 0 < P →
    Measurable (ordinaryWeight P) ∧
    0 < ∫⁻ x, ordinaryWeight P x ∂palmSource ∧
    (∫⁻ x, ordinaryWeight P x ∂palmSource) < ∞ ∧
    IsProbabilityMeasure (ordinaryLaw P)

/-- D7.3 finite reader, pp.109--110,156. from: exact flag embedding,
countability of primal walks, continuous finite edge interpolation. -/
def ObservationMeasurability : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    (∀ j, Measurable (x.finite j)) → ∀ T j q k,
      Measurable (fun ω => (observationArray x T ω).value j q k)

/-- Finite primal path laws, pp.156--157. from: TutteRealization,
normalized flag uniformization, original primal incidence. -/
def PrimalReaders : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    (∀ j, Measurable (x.finite j)) → ∀ q T,
      S17.MeasurableReader (passage x.index x.finite q T) ∧
      S17.Splicing (passage x.index x.finite q T)

/-- E9.1's eventual finite, positive winding quantile branch, p.157.
from: OrdinaryProbability,P8_1,whole-flag mesh. Small finite trees are allowed. -/
def WindingQuantiles : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ j in atTop, IsProbabilityMeasure (windingLaw j) ∧
      0 < S18.windingQuantile (windingLaw j) ε ∧
      S18.windingQuantile (windingLaw j) ε < ∞ ∧
      S18.A windingLaw ε j = (S18.windingQuantile (windingLaw j) ε).toReal ∧
      S18.QuantileBands windingLaw ε

end CriticalFK.I01
