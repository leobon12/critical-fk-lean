import CriticalFK.F10Normalization

/-! The coefficient law is the unique normalized nonnegative disk solution. -/
noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.F10

theorem ennreal_iSup_mul_nat (f g : ℕ → ℝ≥0∞) (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) * (⨆ n, g n) = ⨆ n, f n * g n := by
  apply le_antisymm
  · rw [ENNReal.iSup_mul]
    refine iSup_le fun i => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun j => ?_
    exact (mul_le_mul (hf (le_max_left i j)) (hg (le_max_right i j)) zero_le zero_le).trans
      (le_iSup (fun n => f n * g n) (max i j))
  · exact iSup_le fun n => mul_le_mul (le_iSup f n) (le_iSup g n) zero_le zero_le

theorem diskStep_iSup (f : ℕ → ℕ → ℝ≥0∞) (hf : Monotone f) (p : ℕ) :
    diskStep (fun j => ⨆ n, f n j) p = ⨆ n, diskStep (f n) p := by
  by_cases hp : p = 0
  · subst p; simp [diskStep]
  simp only [diskStep, hp, ↓reduceIte]
  have hprod : ∀ i j,
      (⨆ n, f n i) * (⨆ n, f n j) = ⨆ n, f n i * f n j := by
    intro i j
    exact ennreal_iSup_mul_nat _ _ (fun n m h => hf h i) (fun n m h => hf h j)
  simp_rw [hprod]
  rw [ennreal_sum_iSup_nat]
  · simp_rw [mul_assoc]
    simp_rw [hprod, ENNReal.mul_iSup]
    have hinner (k : ℕ) := ennreal_tsum_iSup_nat
      (fun n l => (Nat.choose (k + l) l : ℝ≥0∞) *
        ((1 / 2) ^ (k + l + 1) * (f n l * f n (p + k - 1))))
      (by intro l n m hnm; dsimp; gcongr <;> exact hf hnm _)
    simp_rw [hinner]
    rw [ennreal_tsum_iSup_nat]
    · rw [ENNReal.mul_iSup]
      apply ENNReal.iSup_add_iSup
      intro n m
      refine ⟨max n m, add_le_add ?_ ?_⟩
      · gcongr <;> exact hf (le_max_left n m) _
      · gcongr <;> exact hf (le_max_right n m) _
    · intro k n m hnm
      apply ENNReal.tsum_le_tsum
      intro l
      gcongr <;> exact hf hnm _
  · intro i n m hnm
    exact mul_le_mul (hf hnm i) (hf hnm _) zero_le zero_le

theorem diskCoeff_fixed : diskStep diskCoeff = diskCoeff := by
  funext p
  change diskStep (fun j => ⨆ n, diskApprox n j) p = ⨆ n, diskApprox n p
  rw [diskStep_iSup diskApprox diskApprox_mono]
  change (⨆ n, diskApprox (n + 1) p) = ⨆ n, diskApprox n p
  apply le_antisymm
  · exact iSup_le fun n => le_iSup (fun n => diskApprox n p) (n + 1)
  · exact iSup_le fun n => (diskApprox_mono (Nat.le_succ n) p).trans
      (le_iSup (fun n => diskApprox (n + 1) p) n)

theorem diskCoeff_zero : diskCoeff 0 = 1 := by
  simp [diskCoeff, diskApprox_zero]

theorem diskCoeff_ne_top (p : ℕ) : diskCoeff p ≠ ⊤ := by
  apply ENNReal.ne_top_of_tsum_ne_top
  rw [diskCoeff_sum]
  norm_num

theorem diskCoeff_le_of_prefixed {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f) : diskCoeff ≤ f := by
  intro p
  apply iSup_le
  intro n
  have h : diskApprox n ≤ f := by
    induction n with
    | zero =>
      intro j
      by_cases hj : j = 0
      · subst j
        have h0 := hf 0
        simpa [diskStep, diskApprox] using h0
      · simp [diskApprox, hj]
    | succ n ih => exact (diskStep_mono ih).trans hf
  exact h p

theorem diskCoeff_unique_normalized {f : ℕ → ℝ≥0∞}
    (hf : diskStep f ≤ f) (hmass : (∑' p, f p) = 2) : f = diskCoeff := by
  have hle := diskCoeff_le_of_prefixed hf
  funext p
  apply le_antisymm _ (hle p)
  by_contra h
  have hlt : diskCoeff p < f p := lt_of_not_ge h
  have hsum := ENNReal.tsum_lt_tsum (by rw [diskCoeff_sum]; norm_num) hle hlt
  rw [diskCoeff_sum, hmass] at hsum
  exact lt_irrefl _ hsum

end CriticalFK.F10
