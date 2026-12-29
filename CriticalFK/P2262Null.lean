import CriticalFK.P2262Step

/-! P2262, part 3: the Cauchy path never jumps into a fixed null set (`jump_null`). Count the steps of a fine grid which are longer than ε and end in an open set of small measure; the density of a step of time d is at most d/(2ε²) away from 0. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open F04 P143 P1644

variable {μ : Measure SP}

/-- **No jump into a null set.** -/
theorem jump_null (hμ : IsC μ) {N : Set ℝ} (hN : volume N = 0) : ∀ᵐ w ∂μ, ∀ t, J w.val t → w.val t ∉ N := by
  have key : ∀ T k : ℕ, μ {w | ∃ t : ℝ≥0, t < T ∧ 0 < t ∧ 1 / ((k : ℝ) + 1) < |w.val t - Function.leftLim w.val t| ∧ w.val t ∈ N} = 0 := by
    intro T k
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
    have e0 : 0 < ε := by positivity
    have bound : ∀ δ : ℝ≥0∞, 0 < δ → μ {w | ∃ t : ℝ≥0, t < T ∧ 0 < t ∧ ε < |w.val t - Function.leftLim w.val t| ∧ w.val t ∈ N} ≤ ENNReal.ofReal (T / (2 * ε ^ 2)) * δ := by
      intro δ hδ
      obtain ⟨U, hNU, hU, hUδ⟩ := N.exists_isOpen_lt_of_lt δ (by rwa [hN])
      let B : ℕ → Set SP := fun n => ⋃ i ∈ Finset.range (T * (n + 1)), {w | ε < |w.val ((i : ℝ≥0) / (n + 1) + 1 / (n + 1)) - w.val ((i : ℝ≥0) / (n + 1))| ∧ w.val ((i : ℝ≥0) / (n + 1) + 1 / (n + 1)) ∈ U}
      have hB : ∀ n, μ (B n) ≤ ENNReal.ofReal (T / (2 * ε ^ 2)) * δ := fun n => by
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => step_bound hμ hU.measurableSet e0 _ (by positivity)).trans ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul' (le_of_eq ?_) hUδ.le
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; field_simp
      have sub : {w : SP | ∃ t : ℝ≥0, t < T ∧ 0 < t ∧ ε < |w.val t - Function.leftLim w.val t| ∧ w.val t ∈ N} ⊆ ⋃ m, ⋂ n ≥ m, B n := by
        rintro w ⟨t, h1, h0, h2, h3⟩
        have nb := leftNeBot h0
        -- the grid around t
        have hc : ∀ n : ℕ, 0 < t * ((n : ℝ≥0) + 1) := fun n => by positivity
        let i : ℕ → ℕ := fun n => ⌈t * ((n : ℝ≥0) + 1)⌉₊ - 1
        have i1 : ∀ n, i n + 1 = ⌈t * ((n : ℝ≥0) + 1)⌉₊ := fun n => Nat.sub_add_cancel (Nat.ceil_pos.2 (hc n))
        have i2 : ∀ n, (i n : ℝ≥0) / (n + 1) < t := fun n => by
          rw [div_lt_iff₀ (by positivity)]
          exact Nat.lt_ceil.1 (by rw [← i1]; exact Nat.lt_succ_self _)
        have i3 : ∀ n, t ≤ (i n : ℝ≥0) / (n + 1) + 1 / (n + 1) := fun n => by
          rw [← add_div, le_div_iff₀ (by positivity)]
          have := Nat.le_ceil (t * ((n : ℝ≥0) + 1))
          rw [← i1] at this; exact_mod_cast this
        have lim0 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have lA : Tendsto (fun n => (i n : ℝ≥0) / (n + 1)) atTop (𝓝[<] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall i2⟩
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => t - 1 / (n + 1)) (h := fun _ => t) ?_ tendsto_const_nhds (fun n => tsub_le_iff_right.2 (i3 n)) fun n => (i2 n).le
          simpa using (tendsto_const_nhds (x := t)).sub lim0
        have lB : Tendsto (fun n => (i n : ℝ≥0) / (n + 1) + 1 / (n + 1)) atTop (𝓝[≥] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall i3⟩
          simpa using (lA.mono_right nhdsWithin_le_nhds).add lim0
        have vA := (w.property.tendsto_nhdsLT_leftLim t).comp lA
        have vB : Tendsto (fun n => w.val ((i n : ℝ≥0) / (n + 1) + 1 / (n + 1))) atTop (𝓝 (w.val t)) := (continuousWithinAt_Ioi_iff_Ici.1 (w.property.isRightContinuous t)).tendsto.comp lB
        have ev := ((vB.sub vA).abs.eventually_const_lt h2).and (vB.eventually_mem (hU.mem_nhds (hNU h3)))
        obtain ⟨m, hm⟩ := eventually_atTop.1 ev
        refine mem_iUnion.2 ⟨m, mem_iInter₂.2 fun n hn => mem_iUnion₂.2 ⟨i n, Finset.mem_range.2 ?_, hm n hn⟩⟩
        have h4 : (i n : ℝ≥0) < T * (n + 1) := ((div_lt_iff₀ (by positivity)).1 (i2 n)).trans (mul_lt_mul_of_pos_right h1 (by positivity))
        exact_mod_cast h4
      refine (measure_mono sub).trans ?_
      have mono : Monotone fun m => ⋂ n ≥ m, B n := fun a b hab => biInter_subset_biInter_left fun n hn => le_trans hab hn
      rw [mono.measure_iUnion]
      exact iSup_le fun m => (measure_mono (biInter_subset_of_mem (le_refl m))).trans (hB m)
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
    have hC : ENNReal.ofReal (T / (2 * ε ^ 2)) + 1 ≠ ⊤ := by finiteness
    refine (bound (η / (ENNReal.ofReal (T / (2 * ε ^ 2)) + 1)) (ENNReal.div_pos (by exact_mod_cast hη.ne') hC)).trans ?_
    rw [zero_add]
    calc _ ≤ (ENNReal.ofReal (T / (2 * ε ^ 2)) + 1) * (η / (ENNReal.ofReal (T / (2 * ε ^ 2)) + 1)) := mul_le_mul' le_self_add le_rfl
      _ = η := ENNReal.mul_div_cancel (by simp) hC
  have h1 : ∀ᵐ w ∂μ, ∀ T k : ℕ, ¬ ∃ t : ℝ≥0, t < T ∧ 0 < t ∧ 1 / ((k : ℝ) + 1) < |w.val t - Function.leftLim w.val t| ∧ w.val t ∈ N :=
    ae_all_iff.2 fun T => ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (key T k)
  filter_upwards [h1] with w hw t hj hn
  have h0 : 0 < t := pos_iff_ne_zero.2 fun e => hj (by rw [e]; exact leftLim_zero _)
  obtain ⟨T, hT⟩ := exists_nat_gt t
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 (Ne.symm hj)))
  exact hw T k ⟨t, hT, h0, hk, hn⟩

end CriticalFK.P2262
#print axioms CriticalFK.P2262.jump_null
