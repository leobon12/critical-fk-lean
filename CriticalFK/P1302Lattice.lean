import CriticalFK.P309Fiber
import CriticalFK.P308Counts

/-! P1302: Gaussian sums on cosets of an integer lattice, with the exact power of the size. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302

theorem exp_neg_sum_le {S : ℝ} (hS : 1 ≤ S) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(n : ℝ) / S)) ≤ ENNReal.ofReal (2 * S) := by
  have hS0 : 0 < S := by linarith
  set q := Real.exp (-1 / S) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have h1 : q ≤ S / (S + 1) := by
    have h := Real.add_one_le_exp (1 / S)
    have : q * Real.exp (1 / S) = 1 := by rw [hq, ← Real.exp_add]; ring_nf; simp
    rw [le_div_iff₀ (by linarith)]
    have h2 : (S + 1) / S ≤ Real.exp (1/S) := by
      rw [add_div, div_self hS0.ne']; linarith
    have h3 : S + 1 ≤ S * Real.exp (1/S) := by rwa [div_le_iff₀ hS0, mul_comm] at h2
    nlinarith
  have hq1 : q < 1 := lt_of_le_of_lt h1 (by rw [div_lt_one (by linarith)]; linarith)
  have he : ∀ n : ℕ, Real.exp (-(n : ℝ) / S) = q ^ n := by
    intro n; rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (summable_geometric_of_lt_one hq0.le hq1), tsum_geometric_of_lt_one hq0.le hq1]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 1 / (S + 1) ≤ 1 - q := by
    have : S / (S+1) = 1 - 1/(S+1) := by field_simp; ring
    linarith
  calc (1 - q)⁻¹ ≤ (1 / (S+1))⁻¹ := inv_anti₀ (by positivity) this
    _ = S + 1 := by simp
    _ ≤ _ := by linarith

/-- The lengths of one item have total weight at most a constant times their unit. -/
theorem count_sum_le {S : ℝ} (hS : 1 ≤ S) :
    ∑' n, S13.positiveCountMass S n ≤ ENNReal.ofReal (10 * S) := by
  have hS0 : 0 < S := by linarith
  have h : ∀ n : ℕ, S13.positiveCountMass S n ≤
      ENNReal.ofReal 5 * ENNReal.ofReal (Real.exp (-(n : ℝ) / S)) := by
    intro n
    unfold S13.positiveCountMass
    split_ifs
    · exact zero_le
    · rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : Real.exp (3/2 : ℝ) ≤ 5 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp (3/2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 1 ^ 3 ≤ 25 := by
          calc _ ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
            _ ≤ _ := by norm_num
        nlinarith [Real.exp_pos (3/2 : ℝ)]
      calc _ ≤ Real.exp (3/2 + -(n : ℝ) / S) := by
            apply Real.exp_le_exp.mpr
            have hsq := sq_nonneg ((n : ℝ) / S - 2)
            have : -(n : ℝ) / S = -((n : ℝ) / S) := by ring
            rw [this]; nlinarith
        _ = Real.exp (3/2) * Real.exp (-(n : ℝ) / S) := Real.exp_add _ _
        _ ≤ _ := by gcongr
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal 5 * ENNReal.ofReal (Real.exp (-(n : ℝ) / S)) :=
        ENNReal.tsum_le_tsum h
    _ ≤ ENNReal.ofReal 5 * ENNReal.ofReal (2 * S) := by
        rw [ENNReal.tsum_mul_left]; gcongr; exact exp_neg_sum_le hS
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- One Gaussian integer has total weight at most a constant times its unit. -/
theorem gauss_sum_le {P : ℝ} (hP : 1 ≤ P) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (-((n : ℝ) / P) ^ 2 / 2)) ≤ ENNReal.ofReal (8 * P) := by
  have hP0 : 0 < P := by linarith
  have h2 : Real.exp (1/2 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp (1/2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1/2 : ℝ)]
  have hterm : ∀ n : ℕ, Real.exp (-((n : ℝ) / P) ^ 2 / 2) ≤ 2 * Real.exp (-(n : ℝ) / P) := by
    intro n
    calc _ ≤ Real.exp (1/2 + -(n : ℝ) / P) := by
          apply Real.exp_le_exp.mpr
          have hsq := sq_nonneg ((n : ℝ) / P - 1)
          have : -(n : ℝ) / P = -((n : ℝ) / P) := by ring
          rw [this]; nlinarith
      _ = Real.exp (1/2) * Real.exp (-(n : ℝ) / P) := Real.exp_add _ _
      _ ≤ _ := by gcongr
  have hhalf : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-((n : ℝ) / P) ^ 2 / 2)) ≤
      ENNReal.ofReal (4 * P) := by
    calc _ ≤ ∑' n : ℕ, ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-(n : ℝ) / P)) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hterm n)
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * P) := by
          rw [ENNReal.tsum_mul_left]; gcongr; exact exp_neg_sum_le hP
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  let g : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-((n : ℝ) / P) ^ 2 / 2))
  have hcover : ∑' n : ℤ, g n ≤ ∑' n : ℕ ⊕ ℕ, g (Sum.elim (fun n : ℕ => (n : ℤ)) (fun n : ℕ => -(n : ℤ)) n) := by
    have hs : Function.Surjective (Sum.elim (fun n : ℕ => (n : ℤ)) (fun n : ℕ => -(n : ℤ))) := by
      intro n
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact ⟨.inl k, rfl⟩
      · exact ⟨.inr k, rfl⟩
    obtain ⟨s, hs⟩ := hs.hasRightInverse
    have := ENNReal.tsum_comp_le_tsum_of_injective hs.injective (fun n : ℕ ⊕ ℕ =>
      g (Sum.elim (fun n : ℕ => (n : ℤ)) (fun n : ℕ => -(n : ℤ)) n))
    simpa only [hs _] using this
  refine hcover.trans ?_
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have e1 : ∀ n : ℕ, g (Sum.elim (fun n : ℕ => (n : ℤ)) (fun n : ℕ => -(n : ℤ)) (.inl n)) =
      ENNReal.ofReal (Real.exp (-((n : ℝ) / P) ^ 2 / 2)) := fun n => by simp [g]
  have e2 : ∀ n : ℕ, g (Sum.elim (fun n : ℕ => (n : ℤ)) (fun n : ℕ => -(n : ℤ)) (.inr n)) =
      ENNReal.ofReal (Real.exp (-((n : ℝ) / P) ^ 2 / 2)) := fun n => by simp [g, neg_div]
  simp only [e1, e2]
  calc _ ≤ ENNReal.ofReal (4*P) + ENNReal.ofReal (4*P) := add_le_add hhalf hhalf
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end CriticalFK.P1302
