import CriticalFK.P1332Local
import CriticalFK.P1298Plan

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction
namespace CriticalFK.P1332
open I01 P1297 P1298

/-- Obtain NuisanceLimit from P1298.Gap4 applied to its Gaps 1,2,3
(owners P1426--P1429); use scalarRatio_limit and scalarRatio_exact in P1332Local. Clip the
continuous limit to [-norm f,norm f], apply P1298.mapping_in_probability to blockRead_weak
(P1332Blocks), blocks_supported and discrepancy_vanishes, then P1298.integral_small.
The limit of the integral of the clipped function follows from blockRead_weak. All block
payloads remain in BlockReadings. This step uses neither cutoff removal nor scalar tightness. -/
def Gap1 : Prop :=
  OnBlockCharts fun p F _ c =>
    ∀ (m : ℕ) (f : ScalarRecord c →ᵇ ℝ),
      CauchySeq (fun j => localizedMean c m (p.scale j) (F j c) f)

/-- Use scalar tightness
P1297.Gap1 (owner P1330) for large durations and bounded block rows. For each nuisance sweep
combine P1298.short_reference with lower_mass and ShortMass; these follow from the separately
assigned P1298.Gaps 1--6 (P1426--P1431). Discrepancies vanish by P1298.discrepancy_vanishes.
First choose a small duration threshold with small probability, then a large upper threshold
using scalar tightness, and choose m with timeCut m = 1 between the two thresholds. A finite
union bound and 0 <= durationCut <= 1 bound cutoffError. Initial scales <= 1 are irrelevant. -/
def Gap2 : Prop :=
  OnBlockCharts fun p F _ c =>
    ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ j in atTop,
      cutoffError c m (p.scale j) (F j c) < ε

/-- Original-sequence scalar identification from its two independent remaining obligations. -/
theorem Gap3_plan (hB : I01.BlockReadoutBorel) (h1 : Gap1) (h2 : Gap2) : P1297.Gap3 :=
  Gap3_outline h1 h2 (scalar_localized_error hB)

end CriticalFK.P1332
