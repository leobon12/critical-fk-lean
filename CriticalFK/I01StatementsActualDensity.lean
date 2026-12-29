import CriticalFK.I01StatementsActualCharts
import CriticalFK.I01DefsCompletion

/-! Closed statements for Lemma 7.16 and the nuisance part of Theorem 7.17. All of
them speak about one record, `chartComparison`; its limits are the data N. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- For every common extraction, separable chart, mark bound and pair of limits. -/
def OnComparisons (S : ∀ {Ω : Type} [MeasurableSpace Ω], PrimaryData Ω → LocalReaders →
    (c : FiniteChartCode) → ℕ → CompletionLimits c → Prop) : Prop :=
  OnBlockCharts fun p F L c => ∀ bound (N : CompletionLimits c),
    IsCompletionLimit p F c bound L N → S p F c bound N

/-- The explicit completed reference is a probability law with independent blocks,
p.123. from: D7_14_actual, S13.D7_14_fiber, L7_11 (splitting makes the completion
fibre nonempty), S13.D7_14_raw. -/
def CompletedReferenceProbability : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P : ℝ, 1 < P →
    IsProbabilityMeasure (completedReferenceLaw c P) ∧
    (completedReferenceLaw c P).map Prod.fst = Measure.pi (fun b => referenceBlockLaw c b P)

/-- The scales of the raw key are the scales of the marked map. from:
MosaicPiece.Valid (sweep clause), sideChange, chartCoordinates. -/
def KeyScalesExact : Prop :=
  ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Separable →
    c.Realized x P m → keyScales c P (rawChartKey c x P m) = finiteScales c x P m

/-- U7.4 atoms, pp.123--124 (S13.U7_4_density_atoms). Every raw chart which occurs in
the map has positive reference mass; the quotient of the two masses is the density.
from: S03.L3_2, S03.E3_3, S08.E5_1, L7_11, E7_1_matrix, D7_14_actual,
CompletedReferenceProbability. -/
def U7_4_density_atoms_actual : Prop :=
  OnBlockCharts fun p _ _ c => ∀ bound j, 1 < p.scale j →
    S13.U7_4_density_atoms (chartLedger p c bound j)

/-- The limits exist along the given sequence of sizes, pp.123--125. The reference
converges because its blocks converge and the completion has a continuous kernel;
the actual law converges because of its density. from: ReferenceBlocksOnExtraction,
S13.U7_4_gaussian, S08.E5_1, S08.L5_10, L7_8, L7_12, U7_4_density_atoms_actual,
ScaleParameterActual, KeyScalesExact. -/
def CompletionLimitExists : Prop :=
  OnBlockCharts fun p F L c => ∀ bound, ∃ N : CompletionLimits c,
    IsCompletionLimit p F c bound L N

/-- U7.4 density, p.124 (S13.U7_4_density): A_P(dv) = w_P(v) R_P(dv), with all payloads.
Given the raw key the tapes of the retained disks are fresh in both laws. from:
U7_4_density_atoms_actual, BlockReadoutBorel, CompletedReferenceProbability,
independence of the tape of the map. -/
def U7_4_density_actual : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    S13.U7_4_density (chartComparison p F c bound N)

/-- U7.4 joint, p.124 (S13.U7_4_joint): (S_P,Z_P,U_P,w_P) converges jointly and the
limiting weight reads only (S,Z). from: U7_4_density_atoms_actual, S13.U7_4_gaussian,
S08.E5_1, S08.L5_10, L7_8, L7_12, S03.L3_2, S03.E3_3, CompletionLimitExists. -/
def U7_4_joint_actual : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    S13.U7_4_joint (chartComparison p F c bound N)

/-- U7.4 exhaustion, pp.124--125 (S13.U7_4_exhaustion): the cut mass is small,
uniformly in the size. from: L7_8, L7_12, S08.P5_11, S08.L5_10,
U7_4_joint_actual, geometric tails of the runs. -/
def U7_4_exhaustion_actual : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    S13.U7_4_exhaustion (chartComparison p F c bound N)

/-- L7.16, pp.123--125 (S13.L7_16). from: U7_4_density_actual, U7_4_joint_actual,
U7_4_exhaustion_actual (glue proved). -/
def L7_16_actual : Prop :=
  OnComparisons fun p F c bound N => (∀ j, 1 < p.scale j) →
    S13.L7_16 (chartComparison p F c bound N)

/-- The result of 7.16 which is used: given the scales S the payloads of the blocks are
independent with their reference laws given S_b, pp.124--125. from: L7_16_actual,
CompletionLimitExists, S13.U7_4_weighted, S13.U7_4_weighted_integrate. -/
def AxesFactorization : Prop :=
  OnCharts fun p _ L _ c bound =>
    let law := (limitChartMeasure p c bound).map
      (fun z => ((L.cut c z).1,fun b => (L.actual c b z).2))
    ∃ (hs : ∀ b, Measurable (scaleParameter c b)) (hμ : ∀ b, IsFiniteMeasure (L.reference c b)),
      letI := hμ
      law = law.fst ⊗ₘ F08.priorKernel (L.reference c) (scaleParameter c) hs

/-- All discrepancies of a key are of smaller order than P: those of the chunks, and in the
retained sweeps the difference of the two sides of every exposed ring. -/
def KeyTypical (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : Prop :=
  (∀ i, |(keyDiscrepancy c k i : ℝ)| ≤ P ^ (3/4 : ℝ)) ∧
  ∀ b i q, ∀ s runs, ((k.1 b).1.1.1.2 i q).2.1 = F14.Step.face s runs →
    |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

/-- The two sides of every ring in every piece of the chart are equal up to P^(3/4). The inner sides in the nuisance
sweeps are not in the raw key. -/
def RingsBalanced (c : FiniteChartCode) (P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  ∀ p ∈ finiteMosaicPieces x P c.key.requests m, ∀ e ∈ p.events, ∀ s runs,
    e.step = F14.Step.face s runs → |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

/-- Given the key, unbalanced rings have at most the root of their total probability. All keys but a vanishing mass
are fair (Markov's inequality and `P1755.unbalanced_rare`). -/
def FairKey {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound j : ℕ) (k : RawChartKey c) : Prop :=
  (finiteChartMeasure p c bound j)[|{z | finiteKey p c j z = k}]
      {z | ¬ RingsBalanced c (p.scale j) (p.finite j z.1) z.2} ≤
    (finiteChartMeasure p c bound j {z | ¬ RingsBalanced c (p.scale j) (p.finite j z.1) z.2}) ^ (1/2 : ℝ)

/-- U7.4 nuisance, pp.123,125 (S13.U7_4_nuisance). Given one raw key the entry modes and
the nuisance trees have a law which depends in the limit on the scales only, for
every converging sequence of keys; so they are independent of the payloads given S.
The supported scales have full measure. from: S03.E3_7, S08.E5_1, S08.P5_11,
S09.P5_17, L7_8, L7_15_stabilization_actual, L7_15_volume_actual, S13.U7_4_gaussian. -/
def U7_4_nuisance_actual : Prop :=
  OnBlockCharts fun p _ L c => ∀ bound, ∃ supported : Set ChartScales,
    (∀ᵐ z ∂limitChartMeasure p c bound, (L.cut c z).1 ∈ supported) ∧
    S13.U7_4_nuisance (A := RawChartKey c) (U := Fin c.blocks → BlockPayload)
      (fun j k _ => finiteChartMeasure p c bound j {z | finiteKey p c j z = k} ≠ 0 ∧
        KeyTypical c (p.scale j) k ∧ FairKey p c bound j k)
      (fun j k => keyScales c (p.scale j) k) supported
      (fun j k _ => finiteRestLaw p c bound j k)
      ((limitChartMeasure p c bound).map fun z =>
        (((L.cut c z).1,fun b => (L.actual c b z).2),(outsideOf c (L.cut c z)).2))

theorem L7_16_actual_of (h₁ : U7_4_density_actual) (h₂ : U7_4_joint_actual)
    (h₃ : U7_4_exhaustion_actual) : L7_16_actual :=
  fun Ω _ p F L h c hc n N hN hp => S13.L7_16_of _ (h₁ Ω p F L h c hc n N hN hp)
    (h₂ Ω p F L h c hc n N hN hp) (h₃ Ω p F L h c hc n N hN hp)

end CriticalFK.I01
