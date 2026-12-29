import CriticalFK.S17StatementsGrowthRepaired
import CriticalFK.S17StatementsComparison
import CriticalFK.F11Proofs
import CriticalFK.P377Quantiles
import CriticalFK.P366Walk

/-! P370. Quantile bands (E9.1), traversals inside a walk (U9.traversal), record scales (E9.2).
None of them has a hypothesis. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P370
open S17

theorem E9_1_of : S17.E9_1 := by
  intro ν hν h0 hfin ε hε hε4
  refine ⟨fun j => S18.A_pos ν ε j, ?_⟩
  have htop : Tendsto (fun j => ν j {∞}) atTop (𝓝 0) := by
    have h : ∀ j, ν j {∞} = 1 - ν j (Iio ∞) := fun j => by
      have := hν j
      rw [← prob_compl_eq_one_sub measurableSet_Iio]
      congr 1
      ext x
      simp
    simp only [h]
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop)) hfin
      (Or.inl ENNReal.one_ne_top)
    simpa using this
  have hb := P377.Quantile_bands_of ν ε hε (by linarith) (by
    filter_upwards [htop.eventually_lt_const (ENNReal.ofReal_pos.2 hε)] with j hj
    exact ⟨hν j, by rw [h0 j]; exact ENNReal.ofReal_pos.2 (by linarith), hj⟩)
  exact hb

theorem E9_2_of : S17.E9_2 := by
  intro A ξ hξ hA hg
  obtain ⟨r, hr, hrec⟩ := F11.diagonal_records A hξ hA hg
  have hw : ∀ i : ℕ, S18.weight ξ (i : ℤ) = F11.shellWeight ξ i := fun i => by
    simp [S18.weight, F11.shellWeight]
  have hb : ∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      A (r n - i) / A (r n) ≤ S18.weight ξ (i : ℤ) + ε := by
    intro i ε hε
    have ht : Tendsto (fun n => (2 : ℝ) ^ (-F11.recordExponent ξ n * (i : ℝ)))
        atTop (𝓝 (F11.shellWeight ξ i)) :=
      (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
        ((F11.recordExponent_tendsto ξ).neg.mul_const (i : ℝ))
    rw [hw]
    filter_upwards [hr.tendsto_atTop (eventually_ge_atTop i),
      ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn hne
    exact (F11.record_ratio A hA hn (hrec n)).trans hne.le
  refine ⟨r, hr, hrec, hb, fun i => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact limsup_le_of_le
    (IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.2
      (Eventually.of_forall fun n => (div_pos (hA (r n - i)) (hA (r n))).le)⟩)
    (hb i ε hε)

theorem U9_traversal_of : S17.U9_traversal := by
  intro Ω O W E hE hpos ω j g s hg hr hm w hw h0 h1
  obtain ⟨v0, v1, L, -⟩ := hE.1 ω j w hw
  have hcr : 0 < g.clearance * s.radius := mul_pos hg.1 hr
  obtain ⟨a, b, -, hab, hb, hT⟩ := P366.traversal_inside hE hg hr hw hm (by linarith)
    (Nat.zero_le _) le_rfl (by rw [v0]; exact h0.le) (by rw [v1]; exact h1.le)
  obtain ⟨p1, p2, -⟩ := L a b hab hb
  refine ⟨a, b, hab, hb, hT, traversalCost_le E ω j g s _ p1 hT, ?_⟩
  rw [PassageData.cost, PassageData.cost, p2]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (hpos j).le
  exact_mod_cast (by omega : b - a ≤ E.edges ω j w)

end CriticalFK.P370
