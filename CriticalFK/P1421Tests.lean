import CriticalFK.P1421General
import CriticalFK.P370Extract

/-! P1421. The three tests at every late scale (U9.6c), from the same pieces of P523. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P1421
open I01

/-- One traversal budget and one probability slack for all late indices. -/
theorem traversal_tests (hU : P523.UpperEstimates) (hL : P523.LowerEstimates)
    (hN : P523.FiniteNormalizations) (e : QuantileLevels) (he : e.Positive)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, ENNReal.ofReal (1 - e.lower + e.lower / 4) ≤
      traversalLaw j (Ici (ENNReal.ofReal ((1 + e.lower / 4) * d * quantileSequence e j))) := by
  obtain ⟨d, B, hd, hdB, hb⟩ := P523.uniform_bounds hU hL e he ξ D hD
  have hB : 0 < B := hd.trans hdB
  obtain ⟨a, ha, hl⟩ := hL ξ D hD (e.lower / 2) (by linarith [he.2.2.1])
    (by linarith [he.2.2.2])
  refine ⟨a / (4 * B), by positivity, ?_⟩
  by_contra h
  obtain ⟨j, hj, hfail⟩ := extraction_of_frequently_atTop
    (by simpa only [Filter.Frequently, not_not] using h : ∃ᶠ j in atTop,
      ¬ (ENNReal.ofReal (1 - e.lower + e.lower / 4) ≤ traversalLaw j
        (Ici (ENNReal.ofReal ((1 + e.lower / 4) * (a / (4 * B)) * quantileSequence e j)))))
  obtain ⟨e₀, he₀, hn⟩ := hN ξ D hD
  obtain ⟨Ω, ms, z, r, -, hindex, hdiv, hfin, hnorm⟩ := hn j hj
  let : MeasurableSpace Ω := ms
  obtain ⟨M, -, hu⟩ := hU ξ D hD (e₀.upper / 2) (by linarith [he₀.1])
    (by linarith [he₀.2.1])
  have hC := P523.positive_of_normalized he₀ hu z hdiv hfin hnorm
  have hc : 0 < P523.factor z ξ D := ENNReal.toReal_pos hC.ne' hfin.ne
  have hlow := hl Ω z hdiv hC hfin 0 (a / 2 * P523.factor z ξ D) (by positivity) (by nlinarith)
  obtain ⟨k, hk, hkL⟩ := ((hb Ω z hdiv hC hfin 0).and hlow).exists
  have h0 : P523.offsetIndex z 0 k = j (r k) := by simp [P523.offsetIndex, hindex]
  rw [P523.ratio_eq] at hk
  have hbudget := P523.strict_budget (P523.unit_pos z ξ 0 k) hB ha hc
    (by linarith [he.2.2.1] : 0 < e.lower / 4) (by linarith [he.2.2.2]) hk.2
  rw [h0] at hbudget hkL
  exact hfail (r k) (((ENNReal.ofReal_le_ofReal (by linarith [he.2.2.1])).trans hkL.2).trans
    (measure_mono (Ici_subset_Ici.2 (ENNReal.ofReal_le_ofReal hbudget))))

/-- U9.6c without backward limits and without a first-failure argument at level e. -/
theorem U9_6c_waits (h₁ : P523.Gap1) (h₂ : P523.Gap2) (h₃ : P523.Gap3) (h₄ : P523.Gap4) :
    I01.U9_6c := by
  intro e he ξ D hD
  have hN := normalizations h₁ h₂ h₃ h₄
  have hξ : 0 < ξ.val := ξ.property
  obtain ⟨K, hK, hb⟩ := bounded_offsets h₁ h₂ hN e he ξ D hD
  obtain ⟨d, hd, ht⟩ := traversal_tests h₁ h₂ hN e he ξ D hD
  have ha (n : ℕ) : 0 < quantileSequence e n := S18.A_pos ..
  have hw : 0 < S18.weight ξ.val (1 : ℕ) := P381.weight_pos _ _
  have hw1 : S18.weight ξ.val (1 : ℕ) ≤ 1 := by
    simp only [S18.weight]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by push_cast; linarith)
  have hKw : K ≤ K / S18.weight ξ.val (1 : ℕ) := by
    rw [le_div_iff₀ hw]; nlinarith
  refine ⟨K / S18.weight ξ.val (1 : ℕ) + 1, d, e.lower / 4, by linarith, hd,
    by linarith [he.2.2.1], by linarith [he.2.2.1], fun σ _ hσξ => ?_⟩
  obtain ⟨m, hm1, hm⟩ := P370.amplification (sub_pos.2 hσξ) K
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (((hb 1).and (hb m)).and ht)
  refine ⟨m, max J (max m 1), hm1, fun j hj => ?_⟩
  obtain ⟨⟨hj1, hjm⟩, hjt⟩ := hJ j ((le_max_left _ _).trans hj)
  have hjm' : m ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hj1' : 1 ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  refine ⟨hjm', hj1', ?_, ?_, ?_, hjt⟩
  · rw [lt_div_iff₀ (ha _), inv_mul_lt_iff₀ (by linarith)]
    have h2 := mul_le_mul_of_nonneg_right hw1 (mul_pos (zero_lt_one.trans hK) (ha j)).le
    nlinarith [hj1.1, ha j, mul_le_mul_of_nonneg_right hKw (ha j).le]
  · rw [div_lt_iff₀ (ha _), add_mul, div_mul_eq_mul_div]
    have h2 : quantileSequence e j ≤
        K * quantileSequence e (j - 1) / S18.weight ξ.val (1 : ℕ) := by
      rw [le_div_iff₀ hw]; linarith [hj1.2]
    linarith [ha (j - 1)]
  · rw [div_lt_iff₀ (ha _)]
    refine hjm.1.trans_lt (mul_lt_mul_of_pos_right ?_ (ha j))
    have h3 := mul_lt_mul_of_pos_right (hm m le_rfl) (P381.weight_pos ξ.val (m : ℤ))
    refine h3.trans_eq ?_
    simp only [S18.weight]
    rw [← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring

/-- (9.13) for the actual unit, from the four pieces of P523 only. -/
theorem E9_13_actual_waits (h₁ : P523.Gap1) (h₂ : P523.Gap2) (h₃ : P523.Gap3)
    (h₄ : P523.Gap4) : I01.E9_13_actual :=
  P524.E9_13_actual_of (U9_6c_waits h₁ h₂ h₃ h₄)

#print axioms U9_6c_waits
end CriticalFK.P1421
