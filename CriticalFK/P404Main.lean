import CriticalFK.P404Irregular
import CriticalFK.P404Measure

/-! Second part of L11.4 (E11.7): grid excess of the actual representatives. -/
noncomputable section
open scoped BigOperators ENNReal Classical
open MeasureTheory
namespace CriticalFK.P404
open CriticalFK.S21

theorem excess_le {n : ℕ} (F G : Leaves n) (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (U : ℝ)
    (hd : G.depth = F.depth)
    (hb : ∀ e, gridBox (s.r (F.depth e)) U (G.time e) = gridBox (s.r (F.depth e)) U (F.time e)) :
    gridExcess G s U ≤ s.g * (2662 * n +
      ∑ j ∈ Finset.range (s.J + 1), ((split F s j U).card : ℝ)) := by
  have hg : 0 ≤ s.g := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hg
  have h1 := irregular_le G s hT hR U (s.J + 1)
  have h2 := irregular_le F s hT hR U (s.J + 1)
  have h3 : ∑ j ∈ Finset.range (s.J + 1), ((shallow F j).card : ℝ) ≤ 5 * n := by
    exact_mod_cast shallow_sum F (s.J + 1)
  calc _ ≤ ∑ j ∈ Finset.range (s.J + 1), (((G.irregularBoxes s U j).card : ℝ) +
          (F.irregularBoxes s U j).card + 2 * (shallow F j).card + (split F s j U).card) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h4 := (m_le_later G s hT hR U j).trans
          (Nat.add_le_add_left (later_bound F G s hT hR U hd hb j) _)
        have h5 : (G.m s U j : ℝ) ≤ (G.nodes (s.r j) j).card +
            ((G.irregularBoxes s U j).card + (F.irregularBoxes s U j).card +
              2 * (shallow F j).card + (split F s j U).card) := by exact_mod_cast h4
        linarith
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        linarith

theorem RepresentativeGridBound_of : CriticalFK.S21.RepresentativeGridBound := by
  refine ⟨1, one_pos, fun ζ hζ => ⟨max 2 ⌈6 / ζ⌉₊, le_max_left _ _, fun R hR => ?_⟩⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hRζ : 6 / ζ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hR)
  have hR1 : (1 : ℝ) < R := by exact_mod_cast (by omega : 1 < R)
  have hg : 0 < Real.log R := Real.log_pos hR1
  refine ⟨2662 * Real.log R, 2, by positivity, by norm_num, ?_⟩
  intro n F replace X s hs hr hF
  subst hs
  have hT : 0 < s.T := by
    have hp : (0 : ℝ) < (s.R : ℝ) ^ s.J := by positivity
    have : 0 < s.r s.J := by linarith
    unfold Scales.r at this
    exact (div_pos_iff_of_pos_right hp).1 this
  refine (measure_mono fun U hU => ?_).trans ((split_markov F s hT hR2 (s.J + 1)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_ofPred_eq] at hU ⊢
    set G := representativeLeaves F replace X s U with hG
    have hb := fun e => representative_box F replace X s hT hR2 U e (hF e).1
    have h1 := hU.trans_le (excess_le F G s hT hR2 U rfl hb)
    have hV : s.g * ∑ j ∈ Finset.range (s.J + 1), ((F.nodes (s.r j) j).card : ℝ) ≤ G.V s U := by
      unfold Leaves.V Leaves.total
      rw [Nat.cast_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hg.le
      have h2 := nodes_card_le F s hT hR2 U j
      unfold Leaves.m at h2 ⊢
      rw [boxes_eq F G s hT hR2 U rfl hb j]
      exact_mod_cast h2
    have h3 : s.g * ((∑ j ∈ Finset.range (s.J + 1), ((F.nodes (s.r j) j).card : ℝ)) / s.R) ≤
        1 / s.R * G.V s U := by
      calc _ = 1 / s.R * (s.g * ∑ j ∈ Finset.range (s.J + 1),
            ((F.nodes (s.r j) j).card : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
    have hgs : s.g = Real.log s.R := rfl
    rw [← hgs] at h1 hg
    refine lt_of_mul_lt_mul_left ?_ hg.le
    linarith
  · rw [div_le_iff₀ hζ] at hRζ
    rw [div_le_iff₀ (by positivity)]
    have h1 : (s.R : ℝ) ≤ (s.R : ℝ) ^ 3 := le_self_pow₀ hR1.le (by norm_num)
    nlinarith

end CriticalFK.P404
