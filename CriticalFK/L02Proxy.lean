import GaussianLQG.LQG.Dimension

noncomputable section
open MeasureTheory Filter Topology Set
open LQGMetric

namespace CriticalFK.L02

/-- A fixed strictly subcritical proxy with the strict boundary-cost margin.
This avoids identifying the special value `d_(sqrt(8/3)) = 4`. -/
theorem exists_proxy_parameter :
    ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ 0 < xiGamma γ ∧ xiGamma γ * Q γ < 1 := by
  obtain ⟨Ω, _, P, hc, hG⟩ := DG.exists_circleAvgProcess
  have hA := LQGDimension.theorem11.1
  have haS : 0 < LQGDimension.aStar := hA.2.2.1
  have hLA := LQGDimension.lambdaAsymptotics_of hA LQGDimension.prop12Upper
    LQGDimension.prop12Lower
  have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
  set η := LQGDimension.aStar / Real.log 16 / 2
  have hη : 0 < η := by positivity
  obtain ⟨ξ₀, hξ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hLA Ω P hc hG η hη)
  have hξ₀' : (0 : ℝ) < ξ₀ := hξ₀
  obtain ⟨g0, g2, _, gξ₀⟩ := Analysis.auxGamma_spec (by norm_num : (0 : ℝ) < 1) hξ₀'
  set γ' := min (min 1 ξ₀) 1 / 2
  have hξ'0 : 0 < xiGamma γ' := DG.xiGamma_pos g0
  have hξ'γ : xiGamma γ' ≤ γ' :=
    div_le_self g0.le (DG.one_le_dGamma DG.chiLeTwo g0 g2)
  have hlam' := hsub ⟨hξ'0, hξ'γ.trans_lt gξ₀⟩ (DG.dgLambda γ')
    (DG.isLFPPExponent_of_dgThm1_5 GaussianLQG.dgThm1_5_holds g0 g2 hG)
  have hpos : 0 < DG.dgLambda γ' := by
    have hp : 0 < xiGamma γ' ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hξ'0 _
    rw [abs_le] at hlam'
    have : η ≤ DG.dgLambda γ' / xiGamma γ' ^ (4 / 3 : ℝ) := by
      have : LQGDimension.aStar / Real.log 16 = 2 * η := by ring
      linarith [hlam'.1]
    have := (le_div_iff₀ hp).1 this
    nlinarith
  refine ⟨γ', g0, g2, hξ'0, ?_⟩
  rw [DG.xiGamma_mul_Q g0]
  linarith

end CriticalFK.L02
