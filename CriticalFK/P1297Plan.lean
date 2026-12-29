import CriticalFK.P1297Scalars

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology

namespace CriticalFK.P1297
open I01

/-- Scalar compact containment, retaining every block payload.
Use nuisanceMass_lengths_sum (P1297Endpoints), P562.nuisanceMass_total_lt_top,
and S13.U7_4_gaussian for Gaussian tails on the exact affine fibre. Control
the endpoint factors and the conditional normalizer, including short lengths.
The block marginals are the extracted referencePairLaw; retain their given
topology and establish tightness there, without assuming a Polish instance. -/
def Gap1 : Prop :=
  OnBlockCharts fun p F _ c => IsTightMeasureSet
    (range (fun j => scalarRecordLaw c (p.scale j) (F j c)))

/-- Sweep-path compact containment. The retained paths are
coordinates of the convergent block parameters. For nuisance words use the
exact length/endpoint conditioning in P1297Endpoints, S12.L7_8_bridges on
positive-duration compact sets, and S08 geometric/run bounds at short times.
Handle duration tending to zero explicitly; the bridge statement assumes
positive limiting duration. Only finitely many sweep coordinates are nonzero. -/
def Gap2 : Prop :=
  OnBlockCharts fun p F _ c => IsTightMeasureSet
    (range (fun j => pathRecordLaw c (p.scale j) (F j c)))

/-- Scalar identification along the ORIGINAL extraction.
Use nuisanceMass_lengths_sum with S13.U7_4_gaussian and S12.L7_8_endpoints
to identify the normalized scalar kernel, then ReferenceBlockLimits to keep
all Borel reader correlations. The duration weight includes endpointLaw;
do not replace it by an independently normalized Gaussian. Treat boundary
strata and lattice offsets in the normalizer, not just positive-time interiors. -/
def Gap3 : Prop :=
  OnBlockCharts fun p F _ c =>
    ∀ f : BoundedContinuousFunction (ScalarRecord c) ℝ,
      CauchySeq (fun j => ∫ e, f e ∂scalarRecordLaw c (p.scale j) (F j c))

/-- Bridge lifting, given LOCAL compactness and scalar identification. Disintegrate the finite words by lengths/endpoints;
their conditional laws are independent endpoint bridges. Apply
S12.L7_8_bridges, convert unit-time paths to physical time, and use compactness
to handle zero-duration limits. Retained paths are already in ScalarRecord.
Every cluster law is thereby fixed by its scalar marginal. This uses neither
the proof of Gap1/2/3 nor an actual-density or factorization statement. -/
def Gap4 : Prop :=
  OnBlockCharts fun p F _ c =>
    IsTightMeasureSet (range (fun j => completedRecordLaw c (p.scale j) (F j c))) →
    (∀ f : BoundedContinuousFunction (ScalarRecord c) ℝ,
      CauchySeq (fun j => ∫ e, f e ∂scalarRecordLaw c (p.scale j) (F j c))) →
    ∀ f : BoundedContinuousFunction (ChartRecord c) ℝ,
      CauchySeq (fun j => ∫ e, f e ∂completedRecordLaw c (p.scale j) (F j c))

theorem Gap1_plan (hB : I01.BlockReadoutBorel)
    (h₁ : Gap1) (h₂ : Gap2) (h₃ : Gap3) (h₄ : Gap4) : P563.Gap1 := by
  have ht : OnBlockCharts fun p F _ c => IsTightMeasureSet
      (range (fun j => completedRecordLaw c (p.scale j) (F j c))) := by
    intro Ω _ p F L hex c hc
    exact record_tight_of_marginals c _ (h₁ Ω p F L hex c hc) (h₂ Ω p F L hex c hc)
  apply Gap1_outline hB ht
  intro Ω _ p F L hex c hc
  exact h₄ Ω p F L hex c hc (ht Ω p F L hex c hc) (h₃ Ω p F L hex c hc)

end CriticalFK.P1297
