import CriticalFK.P1330Tails

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace CriticalFK.P1330
open I01 P1297

/-- First-scale integer tails after the joint normalization.
Use P1297.nuisanceMass_lengths_sum in P1297Endpoints and S13.U7_4_gaussian
on the exact completion fibre. Localize the block rows using reference limits;
control the endpoint tilt and its normalizer, rather than just the Gaussian
envelope. Treat zero mass using normalizeOr. ScalarTails only needs eventual
scales, so P562.nuisanceMass_total_lt_top applies after scale > 1. -/
def Gap1 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ i : Fin c.firsts,
    ScalarTails (fun j => completedReferenceLaw c (p.scale j))
      (fun j k => (k.2.2.1 i : ℝ) / p.scale j)

/-- Duration upper tails, including short-duration normalization.
For retained sweeps use reference block convergence and keyWord's retained
word identity. For nuisance sweeps use P1297.sweepWordMass_length_sum and
S12.L7_8_endpoints together with the Gaussian positiveCountMass tail.
Compare the joint numerator to its own normalizer uniformly on localized
block parameters; small lengths must remain in this comparison. This bound
is independent of the first-scale and discrepancy tail conclusions. -/
def Gap2 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ i : Fin c.key.schema.sweeps,
    ScalarTails (fun j => completedReferenceLaw c (p.scale j))
      (fun j k => ((keyWord c k i.val).length : ℝ) / F05.peelingTime (p.scale j))

/-- Nuisance discrepancy tails at the square-root scale.
Retained nuisance discrepancies vanish, including the normalizeOr fallback.
For the others use P1297.nuisanceMass_lengths_sum to sum words, then control
the completion-fibre/endpoint partition function under shifts of the block
rows induced by e. Combine this with exp(-e^2/(2P)) and Gaussian lattice
sums (S13.U7_4_gaussian); include local block discrepancies when localizing.
The endpoint tilt is part of the partition function, not an independent law. -/
def Gap3 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ i : Fin c.key.schema.chunks,
    ScalarTails (fun j => completedReferenceLaw c (p.scale j))
      (fun j k => (k.2.1 i : ℝ) / Real.sqrt (p.scale j))

/-- The three raw tail estimates and the proved block tightness give the
requested scalar compact containment, retaining all original block payloads. -/
theorem Gap1_plan (hB : I01.BlockReadoutBorel)
    (h₁ : Gap1) (h₂ : Gap2) (h₃ : Gap3) : P1297.Gap1 := by
  apply Gap1_outline
  · intro Ω _ p F L hex c hc
    simp_rw [scalarRecord_firsts hB c _ _ (hex.2.1.1 _ c)]
    have (j : ℕ) : IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) :=
      completedReference_probability c (p.scale j)
    apply tight_array_of_tails _ _ (fun _ => measurable_of_countable _)
    intro i
    by_cases hi : i < c.firsts
    · simpa only [keyScales, dite_eq_left hi] using h₁ Ω p F L hex c hc ⟨i, hi⟩
    · simpa only [keyScales, dite_eq_right hi] using
        scalarTails_zero (fun j => completedReferenceLaw c (p.scale j))
  · intro Ω _ p F L hex c hc
    simp_rw [scalarRecord_durations hB c _ _ (hex.2.1.1 _ c)]
    have (j : ℕ) : IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) :=
      completedReference_probability c (p.scale j)
    apply tight_array_of_tails _ _ (fun _ => measurable_of_countable _)
    intro i
    by_cases hi : i < c.key.schema.sweeps
    · simpa only [keyScales, ite_eq_left hi] using h₂ Ω p F L hex c hc ⟨i, hi⟩
    · simpa only [keyScales, ite_eq_right hi] using
        scalarTails_zero (fun j => completedReferenceLaw c (p.scale j))
  · intro Ω _ p F L hex c hc
    simp_rw [scalarRecord_nuisance hB c _ _ (hex.2.1.1 _ c)]
    have (j : ℕ) : IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) :=
      completedReference_probability c (p.scale j)
    apply tight_array_of_tails _ _ (fun _ => measurable_of_countable _)
    intro i
    by_cases hi : i < c.key.schema.chunks
    · simpa only [keyNuisance, dite_eq_left hi] using h₃ Ω p F L hex c hc ⟨i, hi⟩
    · simpa only [keyNuisance, dite_eq_right hi] using
        scalarTails_zero (fun j => completedReferenceLaw c (p.scale j))
  · exact block_marginal_tight hB

end CriticalFK.P1330
