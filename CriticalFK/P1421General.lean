import CriticalFK.P524Plan
import CriticalFK.P523Plan

/-! P1421. All levels at once: when every normalized extraction at ONE level has a finite upper
factor, the backward ratios of the quantiles at EVERY level are bounded. No counting is needed,
and the traversal clause of the scale test is not used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P1421
open I01

/-- Two-sided comparison of the quantiles at every fixed backward offset. -/
def BoundedOffsets (e : QuantileLevels) (ξ K : ℝ) : Prop :=
  ∀ l : ℕ, ∀ᶠ n in atTop,
    quantileSequence e (n - l) ≤ K * S18.weight ξ l * quantileSequence e n ∧
    S18.weight ξ l * quantileSequence e n ≤ K * quantileSequence e (n - l)

theorem bounded_offsets (hU : P523.UpperEstimates) (hL : P523.LowerEstimates)
    (hN : P523.FiniteNormalizations) (e : QuantileLevels) (he : e.Positive)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    ∃ K : ℝ, 1 < K ∧ BoundedOffsets e ξ.val K := by
  obtain ⟨d, B, hd, hdB, hb⟩ := P523.uniform_bounds hU hL e he ξ D hD
  have hK : 1 < B / d := (one_lt_div hd).2 hdB
  refine ⟨B / d, hK, fun l => ?_⟩
  by_contra h
  obtain ⟨j, hj, hfail⟩ := extraction_of_frequently_atTop
    (by simpa only [Filter.Frequently, not_not] using h :
      ∃ᶠ n in atTop, ¬ (quantileSequence e (n - l) ≤
          B / d * S18.weight ξ.val l * quantileSequence e n ∧
        S18.weight ξ.val l * quantileSequence e n ≤ B / d * quantileSequence e (n - l)))
  obtain ⟨e₀, he₀, hn⟩ := hN ξ D hD
  obtain ⟨Ω, ms, z, r, -, hindex, hdiv, hfin, hnorm⟩ := hn j hj
  let : MeasurableSpace Ω := ms
  obtain ⟨M, -, hu⟩ := hU ξ D hD (e₀.upper / 2) (by linarith [he₀.1])
    (by linarith [he₀.2.1])
  have hC := P523.positive_of_normalized he₀ hu z hdiv hfin hnorm
  obtain ⟨k, hk, hk'⟩ := ((hb Ω z hdiv hC hfin 0).and (hb Ω z hdiv hC hfin l)).exists
  simp only [P523.ratio_eq] at hk hk'
  have h0 : P523.offsetIndex z 0 k = j (r k) := by simp [P523.offsetIndex, hindex]
  have hl : P523.offsetIndex z l k = j (r k) - l := by
    simp only [P523.offsetIndex, hindex, Function.comp_apply]; omega
  have hT := P523.unit_pos z ξ 0 k
  have hw : 0 < S18.weight ξ.val l := P381.weight_pos _ _
  have hul : P523.unit z ξ l k = P523.unit z ξ 0 k * S18.weight ξ.val l := by
    simp [P523.unit, S18.weight_zero]
  have hTl := P523.unit_pos z ξ l k
  rw [h0, le_div_iff₀ hT, div_le_iff₀ hT] at hk
  rw [hl, le_div_iff₀ hTl, div_le_iff₀ hTl, hul] at hk'
  have hc : 0 < P523.factor z ξ D := ENNReal.toReal_pos hC.ne' hfin.ne
  apply hfail (r k)
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hk.1 (mul_pos (hd.trans hdB) hw).le
    nlinarith [mul_le_mul_of_nonneg_left hk'.2 hd.le]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hk.2 (mul_pos hd hw).le
    nlinarith [mul_le_mul_of_nonneg_left hk'.1 (hd.trans hdB).le]

/-- Every backward limit inherits both bounds, for every pair i, i + l. -/
theorem limit_bounds {e : QuantileLevels} {ξ K : ℝ} (h : BoundedOffsets e ξ K)
    {p : ℕ → Prop} {r : ℕ → ℝ} (hr : r ∈ S18.BackwardLimits (quantileSequence e) ξ p)
    (i l : ℕ) : r (i + l) ≤ K * r i ∧ r i ≤ K * r (i + l) := by
  obtain ⟨j, hj, hrun, hlim⟩ := hr
  have ha (n : ℕ) : 0 < quantileSequence e n := S18.A_pos ..
  have hw (n : ℕ) : 0 < S18.weight ξ n := P381.weight_pos _ _
  have hadd : S18.weight ξ (i + l : ℕ) = S18.weight ξ i * S18.weight ξ l := by
    simp only [S18.weight]
    rw [← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hji : Tendsto (fun k => j k - i) atTop atTop := (tendsto_sub_atTop_nat i).comp hj
  have key := hji.eventually (h l)
  constructor
  · refine le_of_tendsto_of_tendsto (hlim (i + l)) ((hlim i).const_mul K) ?_
    filter_upwards [key] with k hk
    rw [Nat.sub_sub] at hk
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (ha _) (hw _)) (mul_pos (ha _) (hw _)), hadd]
    have := mul_le_mul_of_nonneg_right hk.1 (mul_pos (ha (j k)) (hw i)).le
    linarith
  · refine le_of_tendsto_of_tendsto (hlim i) ((hlim (i + l)).const_mul K) ?_
    filter_upwards [key] with k hk
    rw [Nat.sub_sub] at hk
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (ha _) (hw _)) (mul_pos (ha _) (hw _)), hadd]
    have := mul_le_mul_of_nonneg_right hk.2 (mul_pos (ha (j k)) (hw i)).le
    linarith

theorem normalizations (h₁ : P523.Gap1) (h₂ : P523.Gap2) (h₃ : P523.Gap3)
    (h₄ : P523.Gap4) : P523.FiniteNormalizations :=
  P523.normalizations_from_growth h₃ (h₄ h₁ h₂)

/-- Bounded offsets at every level: the statement which gives both tail estimates. -/
def AllBounded : Prop :=
  ∀ e : QuantileLevels, e.Positive → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
    ST2.IsCriticalDG ξ D → ∃ K : ℝ, 1 < K ∧ BoundedOffsets e ξ.val K

/-- With bounded offsets no label at all has a large ratio. -/
theorem Gap1_of_bounded (h : AllBounded) : P524.Gap1 := by
  intro e he ξ D hD σ M d slack _ _ hM _ _ _ m _
  obtain ⟨K, hK, hb⟩ := h e he ξ D hD
  refine ⟨2 * K, by linarith, fun r hr i => Eventually.of_forall fun N => ?_⟩
  have hpos := (P524.backward_positive (fun j => S18.A_pos ..) hM hr).1
  rw [Finset.filter_false_of_mem]
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · intro l _ hl
    have := (limit_bounds hb hr i l).1
    nlinarith [hpos i, mul_pos (zero_lt_one.trans hK) (hpos i)]

/-- The sister piece (P1422) has the same short proof. -/
theorem Gap2_of_bounded (h : AllBounded) : P524.Gap2 := by
  intro e he ξ D hD σ M d slack _ _ hM _ _ _ m _
  obtain ⟨K, hK, hb⟩ := h e he ξ D hD
  refine ⟨2 * K, by linarith, fun r hr i => Eventually.of_forall fun N => ?_⟩
  have hpos := (P524.backward_positive (fun j => S18.A_pos ..) hM hr).1
  rw [Finset.filter_false_of_mem]
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · intro l _ hl
    have := (limit_bounds hb hr i l).2
    rw [le_div_iff₀ (by linarith)] at hl
    nlinarith [hpos i, hpos (i + l), mul_pos (zero_lt_one.trans hK) (hpos (i + l))]

theorem allBounded_waits (h₁ : P523.Gap1) (h₂ : P523.Gap2) (h₃ : P523.Gap3)
    (h₄ : P523.Gap4) : AllBounded :=
  bounded_offsets h₁ h₂ (normalizations h₁ h₂ h₃ h₄)

/-- The target from the four pieces of P523, which P1414 to P1417 own. -/
theorem Gap1_waits (h₁ : P523.Gap1) (h₂ : P523.Gap2) (h₃ : P523.Gap3) (h₄ : P523.Gap4) :
    P524.Gap1 := Gap1_of_bounded (allBounded_waits h₁ h₂ h₃ h₄)

theorem Gap2_waits (h₁ : P523.Gap1) (h₂ : P523.Gap2) (h₃ : P523.Gap3) (h₄ : P523.Gap4) :
    P524.Gap2 := Gap2_of_bounded (allBounded_waits h₁ h₂ h₃ h₄)

theorem U9_6b_waits (h₁ : P523.Gap1) (h₂ : P523.Gap2) (h₃ : P523.Gap3) (h₄ : P523.Gap4) :
    I01.U9_6b :=
  P524.U9_6b_plan (Gap1_waits h₁ h₂ h₃ h₄) (Gap2_waits h₁ h₂ h₃ h₄)

#print axioms Gap1_waits
end CriticalFK.P1421
