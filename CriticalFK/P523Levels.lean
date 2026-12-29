import CriticalFK.P523Bounds
import CriticalFK.P01Parameter

/-! Change of level by extraction of a hypothetical bad subsequence. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
namespace CriticalFK.P523
open I01

theorem compare_sandwiches {x y T c d B d' B' K : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c) (hK : 0 < K)
    (hBK : B ≤ K * d') (hB'K : B' ≤ K * d)
    (hx : d * c ≤ x / T ∧ x / T ≤ B * c)
    (hy : d' * c ≤ y / T ∧ y / T ≤ B' * c) :
    K⁻¹ * y ≤ x ∧ x ≤ K * y := by
  have hxy : x / T ≤ K * (y / T) :=
    hx.2.trans ((mul_le_mul_of_nonneg_right hBK hc).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hy.1 hK.le))
  have hyx : y / T ≤ K * (x / T) :=
    hy.2.trans ((mul_le_mul_of_nonneg_right hB'K hc).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hx.1 hK.le))
  rw [← mul_div_assoc] at hxy hyx
  have hx' := (div_le_div_iff_of_pos_right hT).1 hxy
  have hy' := (div_le_div_iff_of_pos_right hT).1 hyx
  exact ⟨(inv_mul_le_iff₀ hK).2 hy', hx'⟩

theorem level_change_from_estimates (hU : UpperEstimates) (hL : LowerEstimates)
    (hN : FiniteNormalizations) : I01.QuantileLevelChange := by
  intro e e' he he'
  obtain ⟨ξ, D, hD⟩ := P01.exists_critical_metric
  obtain ⟨d, B, hd, hdB, hb⟩ := uniform_bounds hU hL e he ξ D hD
  obtain ⟨d', B', hd', hdB', hb'⟩ := uniform_bounds hU hL e' he' ξ D hD
  let K := max 1 (max (B / d') (B' / d))
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hBK : B ≤ K * d' := (div_le_iff₀ hd').1
    ((le_max_left _ _).trans (le_max_right _ _))
  have hB'K : B' ≤ K * d := (div_le_iff₀ hd).1
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K, hK, ?_⟩
  by_contra h
  have hbad : ∃ᶠ j in atTop, ¬ (K⁻¹ * quantileSequence e' j ≤ quantileSequence e j ∧
      quantileSequence e j ≤ K * quantileSequence e' j) := by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨j, hj, hfail⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨e₀, he₀, hn⟩ := hN ξ D hD
  obtain ⟨Ω, ms, z, r, -, hindex, hdiv, hfin, hnorm⟩ := hn j hj
  letI : MeasurableSpace Ω := ms
  obtain ⟨M, -, hu⟩ := hU ξ D hD (e₀.upper / 2) (by linarith [he₀.1])
    (by linarith [he₀.2.1])
  have hC := positive_of_normalized he₀ hu z hdiv hfin hnorm
  obtain ⟨k, hk, hk'⟩ := ((hb Ω z hdiv hC hfin 0).and
    (hb' Ω z hdiv hC hfin 0)).exists
  simp only [ratio_eq] at hk hk'
  have hx := compare_sandwiches (unit_pos z ξ 0 k) ENNReal.toReal_nonneg
    hK0 hBK hB'K hk hk'
  have hi : offsetIndex z 0 k = j (r k) := by
    simp [offsetIndex, hindex]
  rw [hi] at hx
  exact hfail (r k) hx

end CriticalFK.P523
