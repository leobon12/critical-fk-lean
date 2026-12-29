import CriticalFK.P58BoundaryDiagonal
import CriticalFK.P58BoundaryFarBound

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

/-- Line-shell integration controls the diagonal uniformly before choosing the cutoff. -/
theorem domination_of_factorization_nearPairs (hF : S32.C1_Factorization) (hN : S32.C2_NearPairs) :
    S32.C3_Domination := by
  intro z r K a ha b hb
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using ha.2.1.measure_lt_top⟩
  letI : IsFiniteMeasure (pairVolume K) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict K).prod (volume.restrict K)))
  obtain ⟨C, hC, c, hc, p, hpair⟩ := hN z r K a ha b hb
  let G := logMajorant C c p
  let J : ℝ × ℝ → ℝ := fun q => G (q.1 - q.2)
  let H : ℝ → ℝ × ℝ → ℝ := fun n q =>
    if q ∈ diagonalBand n then J q else (farBound b n) ^ 2
  let ε : ℝ → ℝ := fun n => ∫ q in diagonalBand n, J q ∂pairVolume K
  have mG : Measurable G := logMajorant_measurable _ _ _
  have iJ : Integrable J (pairVolume K) :=
    integrable_sub_kernel ha.2.1 mG (logMajorant_integrable hc C p)
  have hJ (q : ℝ × ℝ) : 0 ≤ J q := logMajorant_nonneg hC.le c p _
  refine ⟨H, ε, tendsto_diagonal_integral mG iJ (logMajorant_nonneg hC.le c p)
    (logMajorant_zero C c p), ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by linarith [ha.2.2.2.1]
  have han : a ≤ n := by linarith [ha.2.2.2.1]
  refine ⟨fun q => by dsimp [H]; split_ifs; exact hJ q; exact sq_nonneg _, ?_,
    integral_nonneg (fun q => hJ q), ?_, ?_⟩
  · change Integrable ((diagonalBand n).piecewise J (fun _ => (farBound b n) ^ 2)) _
    exact Integrable.piecewise (measurableSet_diagonalBand n) iJ.restrict (integrable_const _)
  · apply le_of_eq
    apply setIntegral_congr_fun (measurableSet_diagonalBand n)
    intro q hq
    simp only [H, hq, ite_true]
  · intro x hx y hy hxy k k' hk hk' T hT T' hT'
    by_cases hd : (x,y) ∈ diagonalBand n
    · dsimp [H]
      rw [if_pos hd]
      have hu : 1 < separationTime x y := by
        have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hl := (Real.log_lt_iff_lt_exp hr).2 hd
        rw [Real.norm_eq_abs] at hl
        dsimp [separationTime]
        rw [one_div, Real.log_inv]
        linarith
      exact (hpair n hn x hx y hy hxy hd k k' hk hk' T hT T' hT').2.trans
        (nearEnvelope_le_logMajorant hC.le p hxy hu)
    · dsimp [H]
      rw [if_neg hd]
      exact far_pair_bound hF ha hb han hn1 hx hy (le_of_not_gt hd) hk hk' hT hT'

end CriticalFK.P58.Boundary
