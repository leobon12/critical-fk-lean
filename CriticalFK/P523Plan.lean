import CriticalFK.P523Levels
import CriticalFK.P523Retest

/-! Four independent analytic tasks; the quantile, limit, and retest assembly
is proved below. No gap assumes a quantile-level comparison. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
namespace CriticalFK.P523
open I01

def GrowingQuantiles : Prop :=
  ∀ e : QuantileLevels, e.Positive → Tendsto (quantileSequence e) atTop atTop

/-- The finite-upper selection accepts divergence as a premise, so its proof
is independent of the separate raw-cost escape argument. -/
def FiniteUpperSelections : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ e : QuantileLevels, e.Positive ∧ ∀ j : ℕ → ℕ, StrictMono j →
      Tendsto (quantileSequence e ∘ j) atTop atTop →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (z : OrdinaryExtractions Ω) (r : ℕ → ℕ),
        StrictMono r ∧ z.val.index = j ∘ r ∧
        (z.val.comparison ξ D).C 0 < ∞ ∧
        ((z.val.comparison ξ D).passage 0).denominator =
          fun k => quantileSequence e (z.val.index k)

theorem normalizations_from_growth (hG : GrowingQuantiles) (hF : FiniteUpperSelections) :
    FiniteNormalizations := by
  intro ξ D hD
  obtain ⟨e, he, hselect⟩ := hF ξ D hD
  refine ⟨e, he, ?_⟩
  intro j hj
  have ht := (hG e he).comp hj.tendsto_atTop
  obtain ⟨Ω, ms, z, r, hr, hidx, hfin, hnorm⟩ := hselect j hj ht
  refine ⟨Ω, ms, z, r, hr, hidx, ?_, hfin, hnorm⟩
  rw [S17.PassageData.DivergingUnits, hnorm, hidx]
  exact ht.comp hr.tendsto_atTop

/-- Uniform upper winding probabilities, including upper factor zero.
Use P372.winding_eventually and P372.limsup_measure_le (P372Circuit/Prob),
P368.U9_optima_of, ordinary unit transport, and OrdinaryCostMarginals.
The additional task is uniform reference-circuit cutoffs before Ω,z: identify
the limit law from the finite marginal and NormalizedComparison clauses,
then take a cutoff at η/2 and convert limsup to the eventual CDF at η.
Allowed named inputs: OrdinaryExtractionInput, OrdinaryCostMarginals. -/
def Gap1 : Prop := UpperEstimates

/-- Uniform lower winding AND traversal probabilities at the rigid factor.
Use I01.P9_7, P372.limit_pair, winding_witness/traversal_witness,
isCompact_farPairs/isCompact_crossPairs and exists_advance (P372Lower/Prob).
Identify the reference metric law across extractions from their finite laws;
choose a common positive compact-pair distance cutoff, then use η/2 slack
and OrdinaryCostMarginals. The winding witness also uses vanishing mesh.
Allowed named inputs: P9_7, OrdinaryExtractionInput, OrdinaryCostMarginals. -/
def Gap2 : Prop := LowerEstimates

/-- Raw winding quantiles escape at every level in (0,1).
Adapt P370.raw_escape/traversalCost_large (P370Raw) to the nontrivial
subtraversal of a winding walk, using P372.winding_witness and ordinary
extraction with constant unit 1. Handle the total fallback separately:
finite topological circuits must give vanishing infinity mass; use
P377.Quantile_nonzero_finite_of and sharp CDF inversion, not just A_pos.
Allowed named inputs: OrdinaryExtractionExists, OrdinaryExtractionInput,
OrdinaryCostMarginals. -/
def Gap3 : Prop := GrowingQuantiles

/-- Small-level finite-upper selection, conditional on the raw CDF estimates
and divergence. Use equation_from_estimates/retest_from_estimates for strict
retests, P524.bootstrap and P381.U9_6b_counting_of for first failures, and
P366.L9_2_upper_of P365.U9_upper_chain_of for finite upper comparison.
Use OrdinaryExtractionExists/Input and OrdinaryCostMarginals, selecting Ω
after the subsequence; specialize the P370 growth argument at a small level.
Check α≤1 and closed-shell transport. -/
def Gap4 : Prop := UpperEstimates → LowerEstimates → FiniteUpperSelections

theorem QuantileLevelChange_plan (h₁ : Gap1) (h₂ : Gap2) (h₃ : Gap3) (h₄ : Gap4) :
    I01.QuantileLevelChange :=
  level_change_from_estimates h₁ h₂ (normalizations_from_growth h₃ (h₄ h₁ h₂))

theorem E9_12_plan (h₁ : Gap1) (h₂ : Gap2) : I01.E9_12 :=
  equation_from_estimates h₁ h₂

theorem U9_6a_plan (h₁ : Gap1) (h₂ : Gap2) : I01.U9_6a :=
  retest_from_estimates h₁ h₂

end CriticalFK.P523

#print axioms CriticalFK.P523.QuantileLevelChange_plan
#print axioms CriticalFK.P523.E9_12_plan
#print axioms CriticalFK.P523.U9_6a_plan
#print axioms CriticalFK.P523.L9_8_of
