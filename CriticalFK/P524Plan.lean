import CriticalFK.P524Extraction
import CriticalFK.P524Growth

/-! Five independent analytic obligations for the ordinary three-test bootstrap.
The diagonal extraction, counting, first-failure argument and conversion to
all real scales are proved in the accompanying P524 modules. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P524

/-- Large backward ratios cannot occupy a tenth of infinitely many blocks.
Use the lower half of S17.L9_2, the traversal clause of the actual ScaleTest,
OrdinaryCostMarginals and the corrected buffered ordinary extraction input.
Retest at offset i to contradict its winding quantile; keep a strict loss
before passing to limits (P372Retest, P377Quantiles). -/
def Gap1 : Prop :=
  ∀ (e : I01.QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ σ M d slack : ℝ, 0 < σ → σ < ξ.val → 1 < M → 0 < d →
    0 < slack → slack < e.lower → ∀ m : ℕ, 0 < m →
    ∃ L : ℝ, 1 < L ∧
      ∀ r ∈ S18.BackwardLimits (I01.quantileSequence e) ξ.val
        (S18.ScaleTest (I01.quantileSequence e) I01.traversalLaw e.lower σ M d slack m),
      ∀ i : ℕ, ∀ᶠ N : ℕ in atTop,
        (((Finset.Icc N (2 * N)).filter
          (fun l => L * r i ≤ r (i + l))).card : ℝ) ≤ N / 10 + 1

/-- Small backward ratios cannot occupy a tenth of infinitely many blocks.
Use the upper half of S17.L9_2 and winding quantile success to obtain an upper
factor too small for the winding lower-quantile bound at i. Use buffered
winding records in the wider cover band, not convergence of raw costs.
Inputs: OrdinaryCostMarginals, corrected extraction input, P372Retest,
P377Quantiles. The constant is uniform over r and i. -/
def Gap2 : Prop :=
  ∀ (e : I01.QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ σ M d slack : ℝ, 0 < σ → σ < ξ.val → 1 < M → 0 < d →
    0 < slack → slack < e.lower → ∀ m : ℕ, 0 < m →
    ∃ L : ℝ, 1 < L ∧
      ∀ r ∈ S18.BackwardLimits (I01.quantileSequence e) ξ.val
        (S18.ScaleTest (I01.quantileSequence e) I01.traversalLaw e.lower σ M d slack m),
      ∀ i : ℕ, ∀ᶠ N : ℕ in atTop,
        (((Finset.Icc N (2 * N)).filter
          (fun l => r (i + l) ≤ r i / L)).card : ℝ) ≤ N / 10 + 1

/-- Bounded backward quantile ratios give a finite upper comparison factor.
Apply S17.L9_2_upper with all sufficiently late labels and the bounded ratio
constant. Convert winding-law bounds using OrdinaryCostMarginals and buffered
records; use QuantileLevelChange to reach the cover's small probability level.
Use the wider-band extraction input and P9_7_optima to read C. No rigidity or
first-failure assertion is required. -/
def Gap3 : Prop :=
  ∀ (e : I01.QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    FiniteUpper e ξ D

/-- Uniform three-test retests once the upper comparison factor is finite.
Apply I01.L9_8 to levels with the same upper coordinate and half the lower
coordinate. U9_6a then permits one fixed smaller d and probability slack.
E9_12 bounds all integer-offset ratios above and below; choose M from these
bounds and m from 2^(-(ξ-σ)m) tending to zero (P381.weight_tendsto).
This needs no backward-limit estimate or upper-cover argument. -/
def Gap4 : Prop :=
  ∀ (e : I01.QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ M d slack : ℝ, 1 < M ∧ 0 < d ∧ 0 < slack ∧ slack < e.lower ∧
      ∀ σ : ℝ, 0 < σ → σ < ξ.val →
        ∃ m : ℕ, 0 < m ∧ FiniteScaleRetests e ξ D σ M d slack m

/-- Specialize initial subcritical lower growth to the fixed ordinary laws.
Use S17.L9_3_repaired (P370Growth) with OrdinaryExtractionExists and the
corrected input, plus the finite winding-law nondegeneracy and marginals.
The extraction chooses its carrier after the subsequence: replay the local
run_escape proof if a fixed-carrier ScaleCompactness adapter is unavailable.
Transfer small quantile levels with QuantileLevelChange. -/
def Gap5 : Prop :=
  ∀ (e : I01.QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    F11.LowerGrowth (I01.quantileSequence e) ξ.val

theorem U9_6b_plan (g1 : Gap1) (g2 : Gap2) : I01.U9_6b := by
  intro e he ξ D hD σ M d slack hσ hσξ hM hd hs hse m hm
  obtain ⟨U, hU, hu⟩ := g1 e he ξ D hD σ M d slack hσ hσξ hM hd hs hse m hm
  obtain ⟨V, hV, hv⟩ := g2 e he ξ D hD σ M d slack hσ hσξ hM hd hs hse m hm
  let L := max U V
  have hL : 1 < L := hU.trans_le (le_max_left _ _)
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hV0 : 0 < V := zero_lt_one.trans hV
  refine ⟨L, hL, fun r hr => ?_⟩
  obtain ⟨hpos, h0⟩ := backward_positive (fun j => S18.A_pos ..) hM hr
  have hmajor (i : ℕ) : ∀ᶠ N : ℕ in atTop,
      (4 : ℝ) * N / 5 - 2 ≤ ((Finset.Icc N (2 * N)).filter
        (fun l => r i / L < r (i + l) ∧ r (i + l) < L * r i)).card := by
    filter_upwards [hu r hr i, hv r hr i] with N hhi hlo
    apply majority_of_tails
    · apply le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hlo
      intro l hl
      simp only [Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans
        (div_le_div_of_nonneg_left (hpos i).le hV0 (le_max_right _ _))⟩
    · apply le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hhi
      intro l hl
      simp only [Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos i).le).trans hl.2⟩
  exact ⟨hpos, h0, hmajor, P381.U9_6b_counting_of r L hL hpos hmajor⟩

theorem U9_6c_plan (g3 : Gap3) (g4 : Gap4) (g5 : Gap5)
    (hb : I01.U9_6b) (hex : I01.OrdinaryExtractionExists) : I01.U9_6c := by
  intro e he ξ D hD
  obtain ⟨M, d, slack, hM, hd, hs, hse, htest⟩ := g4 e he ξ D hD
  refine ⟨M, d, slack, hM, hd, hs, hse, fun σ hσ hσξ => ?_⟩
  obtain ⟨m, hm, ht⟩ := htest σ hσ hσξ
  have hg := g5 e he ξ D hD
  obtain ⟨J, hJ⟩ := bootstrap (fun j => S18.A_pos ..) ξ.property hM hg
    (hb e he ξ D hD σ M d slack hσ hσξ hM hd hs hse m hm)
    (retest_on_bounded hex hg (g3 e he ξ D hD) ht)
  exact ⟨m, J, hm, hJ⟩

#print axioms U9_6b_plan
#print axioms U9_6c_plan
#print axioms E9_13_actual_of
end CriticalFK.P524
