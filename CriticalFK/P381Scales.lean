import CriticalFK.S18StatementsUnits
import CriticalFK.S18StatementsScale

/-! P381: the elementary statements of Section 9 on the scale sequence
(U9.6b-counting, E9.4, E9.6). No hypotheses. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P381

theorem weight_pos (ξ : ℝ) (i : ℤ) : 0 < S18.weight ξ i :=
  Real.rpow_pos_of_pos two_pos _

theorem weight_tendsto {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun m : ℕ => S18.weight ξ m) atTop (𝓝 0) := by
  have h (m : ℕ) : S18.weight ξ m = ((2 : ℝ) ^ (-ξ)) ^ m := by
    rw [S18.weight, Int.cast_natCast, Real.rpow_mul two_pos.le, Real.rpow_natCast]
  simp_rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg two_pos.le _)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hξ))

theorem E9_4_of : S18.E9_4 := by
  refine ⟨fun ξ i m => ⟨weight_pos ξ i, ?_, ?_⟩, fun ξ hξ => weight_tendsto hξ,
    fun E T ω j w => rfl⟩
  · simp only [S18.weight]
    rw [← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  · simp only [S18.weight]
    rw [← Real.rpow_add two_pos]
    congr 1; push_cast; ring

theorem E9_6_of : S18.E9_6 := by
  intro ξ K e a hξ hK he ha
  have hc : 0 < K + 16 * e := by positivity
  have h := (weight_tendsto hξ).eventually (gt_mem_nhds (show 0 < a / 2 / (K + 16 * e) by positivity))
  obtain ⟨m, hm, hm0⟩ := (h.and (eventually_gt_atTop 0)).exists
  rw [lt_div_iff₀ hc] at hm
  refine ⟨m, hm0, fun w hw => ?_⟩
  have hu : 0 < w * S18.weight ξ m := mul_pos hw (weight_pos ξ m)
  refine ⟨hu, mul_pos (by positivity) hu, ?_⟩
  have := mul_lt_mul_of_pos_left hm hw
  linarith

theorem U9_6b_counting_of : S18.U9_6b_counting := by
  intro r L hL hr h i j
  have hL0 : 0 < L := one_pos.trans hL
  obtain ⟨N, hi, hj, hN⟩ := ((h i).and ((h j).and (eventually_gt_atTop (10 + 2 * i + 2 * j)))).exists
  set G : ℕ → Finset ℕ := fun i => (Finset.Icc N (2 * N)).filter
    (fun l => r i / L < r (i + l) ∧ r (i + l) < L * r i) with hG
  have hmem : ¬ Disjoint ((G i).map (addLeftEmbedding i)) ((G j).map (addLeftEmbedding j)) := by
    intro hd
    have hsub : (G i).map (addLeftEmbedding i) ∪ (G j).map (addLeftEmbedding j) ⊆
        Finset.Icc N (2 * N + i + j) := by
      intro k hk
      simp only [hG, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_Icc,
        addLeftEmbedding_apply] at hk ⊢
      rcases hk with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;> omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, Nat.card_Icc] at hc
    have hc' : (G i).card + (G j).card ≤ N + 1 + i + j := by omega
    have h1 : ((G i).card : ℝ) + (G j).card ≤ N + 1 + i + j := by exact_mod_cast hc'
    have h2 : (10 : ℝ) + 2 * i + 2 * j < N := by exact_mod_cast hN
    have hi' : (4 : ℝ) * N / 5 - 2 ≤ (G i).card := hi
    have hj' : (4 : ℝ) * N / 5 - 2 ≤ (G j).card := hj
    linarith
  obtain ⟨k, hk, hk'⟩ := Finset.not_disjoint_iff.1 hmem
  simp only [hG, Finset.mem_map, Finset.mem_filter, addLeftEmbedding_apply] at hk hk'
  obtain ⟨l, ⟨-, a1, a2⟩, rfl⟩ := hk
  obtain ⟨l', ⟨-, b1, b2⟩, hl'⟩ := hk'
  rw [hl'] at b1 b2
  rw [div_lt_iff₀ hL0] at a1 b1
  have key {x y z : ℝ} (h1 : x < z * L) (h2 : z < L * y) : x ≤ L ^ 2 * y := by
    nlinarith [mul_lt_mul_of_pos_right h2 hL0]
  refine ⟨?_, (div_le_iff₀ (hr j)).2 (key a1 b2)⟩
  rw [le_div_iff₀ (hr j), inv_mul_le_iff₀ (by positivity)]
  exact key b1 a2

end CriticalFK.P381
