import CriticalFK.P05CircleBlock
import HigherDimLQGContinuity.ConvTransfer.Moments

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric DFGPS
open TopologicalSpace

namespace CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

def blockSup (H : ℝ → ℂ → Ω → ℝ) (ρ : ℝ) (w : ℂ) (R : NNReal) (ω : Ω) : ℝ :=
  ⨆ t : BlkIdx R, |circleBlock H ρ w t ω|

lemma blockSup_nonneg (hH : IsCircleAvgVersion h P H)
    {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (R : NNReal) (ω : Ω) :
    0 ≤ blockSup H ρ w R ω := by
  exact (abs_nonneg _).trans (le_ciSup
    ((isCompact_range (circleBlock_cont hH hρ w R ω).abs).bddAbove)
    (Classical.choice (inferInstance : Nonempty (BlkIdx R))))

lemma blockSup_measurable (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (R : NNReal) :
    Measurable (blockSup H ρ w R) := by
  obtain ⟨v, hv⟩ := exists_dense_seq (BlkIdx R)
  have he : blockSup H ρ w R = fun ω => ⨆ n, |circleBlock H ρ w (v n) ω| := by
    funext ω
    exact SupTail.iSup_eq_iSup_seq (fun ω => (circleBlock_cont hH hρ w R ω).abs) hv ω
  rw [he]
  apply Measurable.iSup
  intro n
  exact continuous_abs.measurable.comp
    ((hm _ (mul_pos hρ (v n).r_pos) _).sub (hm _ (by positivity) _))

/-- A fixed deterministic exponential-moment bound, uniform over all cells. -/
theorem blockSup_exp_moment (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) (R : NNReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ w : ℂ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (3 * blockSup H ρ w R ω)) ∂P ≤
        ENNReal.ofReal C := by
  have := hh.gaussian.isProbabilityMeasure
  let M := blkM R
  let V : ℝ := 16 + 4 * R
  refine ⟨Real.exp (3 * (M + 4 * 3 * V)) +
      2 * Real.exp (2 * 3 * M) * Real.exp (-3 * (M + 4 * 3 * V)), by positivity, ?_⟩
  intro ρ hρ w
  apply HigherDimLQGContinuity.convEnv_lintegral_exp_of_gaussian_tail
    (blockSup_nonneg hH hρ w R) (blockSup_measurable hH hm hρ w R).aemeasurable
    (show 0 ≤ M by dsimp [M, blkM]; positivity) (show 0 < V by dsimp [V]; positivity)
    (by norm_num)
  intro u hu
  have ht := circleBlock_tail hh hH hρ w R hu
  rw [Real.sq_sqrt (by positivity)] at ht
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ht

end CriticalFK.P05
