import CriticalFK.P1299Lattice
import CriticalFK.P1299Limit
import CriticalFK.P1299Cap
import CriticalFK.I01StatementsActualDensity
import CriticalFK.I01StatementsBlockExtraction

/-! The five missing facts for `P563.Gap3`, as closed propositions. The discrepancies of the
nuisance chunks are identified by a shift: no normalizing constant, no limit of the reference
law and no independence of blocks occurs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1299
open I01

/-- Limiting outer size of a nuisance chunk, read from the scales. -/
def chunkScale (c : FiniteChartCode) (s : ChartScales) (i : Nuis c) : ℝ :=
  s.1 (c.key.schema.first.idxOf (.outer i.1.val))

theorem chunkScale_continuous (c : FiniteChartCode) : Continuous (chunkScale c) :=
  continuous_pi fun _ => (continuous_apply _).comp continuous_fst

/-- Scales and nuisance discrepancies of one raw key. -/
def keyPair (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ChartScales × (Nuis c → ℝ) :=
  (keyScales c P k, fun i => keyNuisance c P k i.1.val)

/-- The likelihood quotient of one raw key; it is ∞ where only the reference mass is 0. -/
def keyLikelihood {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (bound j : ℕ) (k : RawChartKey c) : ℝ≥0∞ :=
  finiteChartMeasure p c bound j {z | finiteKey p c j z = k} /
    completedReferenceLaw c (p.scale j) {k}

/-- Keys with bounded nuisance discrepancies and nuisance chunks of macroscopic size. -/
def keyTube (c : FiniteChartCode) (P K : ℝ) : Set (RawChartKey c) :=
  {k | ∀ i, K⁻¹ ≤ chunkScale c (keyPair c P k).1 i ∧ chunkScale c (keyPair c P k).1 i ≤ K ∧
    |(keyPair c P k).2 i| ≤ K}

end CriticalFK.P1299
