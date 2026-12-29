import CriticalFK.P660Resample

/-! P652: almost surely every list of numbers meets every interval (the proof of P661.marks_dense, here before a fan is known). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P652

theorem seed_gap {u v : ℝ} (h0 : 0 ≤ u) (h1 : u < v) (h2 : v ≤ 1) : I01.seedLaw (Ioo u v)ᶜ < 1 := by
  have hs : I01.seedLaw (Ioo u v) = ENNReal.ofReal (v - u) := by
    unfold I01.seedLaw
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (show Ioo u v ⊆ Ico 0 1 from fun x hx => ⟨h0.trans hx.1.le, hx.2.trans_le h2⟩), Real.volume_Ioo]
  rw [prob_compl_eq_one_sub measurableSet_Ioo, hs]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 (sub_pos.2 h1)).ne'

theorem marks_dense : ∀ᵐ m ∂P660.marksLaw, ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, m b (n + 1) ∈ Ioo u v := by
  have key : ∀ (b : List ℕ) (p q : ℚ), ∀ᵐ m ∂P660.marksLaw, (0 : ℝ) ≤ p → (p : ℝ) < q → (q : ℝ) ≤ 1 → ∃ n, m b (n + 1) ∈ Ioo (p : ℝ) q := by
    intro b p q
    by_cases hpq : (0 : ℝ) ≤ p ∧ (p : ℝ) < q ∧ (q : ℝ) ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hpq
      let S : Set (ℕ → ℝ) := {f | ∀ n, f (n + 1) ∉ Ioo (p : ℝ) q}
      have hS : MeasurableSet S := by
        have : S = ⋂ n, (fun f : ℕ → ℝ => f (n + 1)) ⁻¹' (Ioo (p : ℝ) q)ᶜ := by ext f; simp [S]
        rw [this]; exact .iInter fun n => measurable_pi_apply _ measurableSet_Ioo.compl
      have h4 : Measure.infinitePi (fun _ : ℕ => I01.seedLaw) S = 0 := by
        have h5 : ∀ N : ℕ, Measure.infinitePi (fun _ : ℕ => I01.seedLaw) S ≤ I01.seedLaw (Ioo (p : ℝ) q)ᶜ ^ N := fun N => by
          refine (measure_mono (t := Set.pi ((Finset.range N).image Nat.succ : Finset ℕ) fun _ => (Ioo (p : ℝ) q)ᶜ) fun f hf i hi => ?_).trans ?_
          · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
            exact hf n
          · rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_Ioo.compl, Finset.prod_const,
              Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]
        exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (seed_gap h1 h2 h3)) h5) zero_le
      have h6 : P660.marksLaw ((fun m : List ℕ → ℕ → ℝ => m b) ⁻¹' S) = 0 := by
        have h7 := Measure.infinitePi_map_eval (fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw) b
        rw [← h7, Measure.map_apply (measurable_pi_apply b) hS] at h4
        exact h4
      refine (measure_eq_zero_iff_ae_notMem.1 h6).mono fun z hz _ _ _ => ?_
      by_contra hn
      exact hz fun n hm => hn ⟨n, hm⟩
    · exact Eventually.of_forall fun z a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hpq
  filter_upwards [ae_all_iff.2 fun b => ae_all_iff.2 fun p => ae_all_iff.2 (key b p)] with z hz b u v h1 h2 h3
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
  obtain ⟨n, hn1, hn2⟩ := hz b p q (h1.trans hp1.le) hq1 (hq2.le.trans h3)
  exact ⟨n, hp1.trans hn1, hn2.trans hq2⟩

end CriticalFK.P652
#print axioms CriticalFK.P652.marks_dense
