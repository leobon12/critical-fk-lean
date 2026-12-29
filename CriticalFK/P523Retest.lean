import CriticalFK.P523Bounds

/-! One strict traversal retest for every fixed offset. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
namespace CriticalFK.P523
open I01

theorem strict_budget {A T B a c s : ℝ} (hT : 0 < T) (hB : 0 < B)
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) (hs1 : s < 1)
    (hA : A / T ≤ B * c) : (1 + s) * (a / (4 * B)) * A ≤ (a / 2 * c) * T := by
  have hA' := (div_le_iff₀ hT).1 hA
  have hm := mul_le_mul_of_nonneg_left hA'
    (show 0 ≤ (1 + s) * (a / (4 * B)) by positivity)
  have heq : (1 + s) * (a / (4 * B)) * (B * c * T) =
      (1 + s) * (a * c * T) / 4 := by field_simp
  rw [heq] at hm
  have hp : 0 < a * c * T := by positivity
  nlinarith [mul_lt_mul_of_pos_right hs1 hp]

theorem retest_from_estimates (hU : UpperEstimates) (hL : LowerEstimates) :
    I01.U9_6a := by
  intro e he ξ D hD
  obtain ⟨d, B, hd, hdB, hb⟩ := uniform_bounds hU hL e he ξ D hD
  have hB : 0 < B := hd.trans hdB
  obtain ⟨M, -, hu⟩ := hU ξ D hD (e.upper / 2) (by linarith [he.1])
    (by linarith [he.2.1])
  obtain ⟨a, ha, hl⟩ := hL ξ D hD (e.lower / 2) (by linarith [he.2.2.1])
    (by linarith [he.2.2.2])
  refine ⟨d, B, a / (4 * B), hd, hdB, by positivity, ?_⟩
  intro Ω _ z
  dsimp only
  intro hdiv hfin hnorm
  have hn : ((z.val.comparison ξ D).passage 0).denominator =
      fun k => quantileSequence e (z.val.index k) := hnorm
  have hC := positive_of_normalized he hu z hdiv hfin hn
  have hc : 0 < factor z ξ D := ENNReal.toReal_pos hC.ne' hfin.ne
  have hr0 (k : ℕ) : (ordinaryQuantiles Ω e ξ D).ratio z 0 k = 1 := by
    rw [ratio_eq]
    have hunit : unit z ξ 0 k = quantileSequence e (z.val.index k) := congrFun hn k
    simp only [offsetIndex, sub_zero, Int.toNat_natCast, hunit]
    exact div_self (S18.A_pos windingLaw e.upper (z.val.index k)).ne'
  obtain ⟨k, hk⟩ := (hb Ω z hdiv hC hfin 0).exists
  rw [hr0] at hk
  have hlo : 1 / B ≤ factor z ξ D := (div_le_iff₀ hB).2 (by nlinarith [hk.2])
  have hhi : factor z ξ D ≤ 1 / d := (le_div_iff₀ hd).2 (by nlinarith [hk.1])
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal hlo).trans_eq (ENNReal.ofReal_toReal hfin.ne)
  · exact (ENNReal.ofReal_toReal hfin.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hhi)
  · intro r
    refine ⟨e.lower / 4, by linarith [he.2.2.1], by linarith [he.2.2.1], ?_⟩
    have ht : 0 < a / 2 * factor z ξ D := by positivity
    have hlow := hl Ω z hdiv hC hfin r (a / 2 * factor z ξ D) ht (by nlinarith)
    filter_upwards [hb Ω z hdiv hC hfin r, hlow] with k hk hkL
    have hbudget : (1 + e.lower / 4) * (a / (4 * B)) *
        quantileSequence e (offsetIndex z r k) ≤
        (a / 2 * factor z ξ D) * unit z ξ r k := by
      apply strict_budget (unit_pos z ξ r k) hB ha hc
        (by linarith [he.2.2.1]) (by linarith [he.2.2.2])
      simpa only [ratio_eq] using hk.2
    exact ((ENNReal.ofReal_le_ofReal (by linarith [he.2.2.1])).trans hkL.2).trans
      (measure_mono (Ici_subset_Ici.2 (ENNReal.ofReal_le_ofReal hbudget)))

end CriticalFK.P523
