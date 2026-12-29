import CriticalFK.F10DiskMass
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Normalization, derived from the least disk recursion. -/
noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.F10

theorem ennreal_sum_iSup_nat {α : Type*} (f : ℕ → α → ℝ≥0∞)
    (hf : ∀ a, Monotone (fun n => f n a)) (s : Finset α) :
    (∑ a ∈ s, ⨆ n, f n a) = ⨆ n, ∑ a ∈ s, f n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih]
    apply ENNReal.iSup_add_iSup
    intro i j
    refine ⟨max i j, add_le_add (hf a (le_max_left _ _)) ?_⟩
    exact Finset.sum_le_sum fun b _ => hf b (le_max_right _ _)

theorem ennreal_tsum_iSup_nat {α : Type*} (f : ℕ → α → ℝ≥0∞)
    (hf : ∀ a, Monotone (fun n => f n a)) :
    (∑' a, ⨆ n, f n a) = ⨆ n, ∑' a, f n a := by
  simp_rw [ENNReal.tsum_eq_iSup_sum, ennreal_sum_iSup_nat f hf]
  exact iSup_comm

theorem ennreal_iSup_square_nat (f : ℕ → ℝ≥0∞) (hf : Monotone f) :
    (⨆ n, f n) * (⨆ n, f n) = ⨆ n, f n * f n := by
  apply le_antisymm
  · rw [ENNReal.iSup_mul]
    refine iSup_le fun i => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun j => ?_
    exact (mul_le_mul (hf (le_max_left i j)) (hf (le_max_right i j)) zero_le zero_le).trans
      (le_iSup (fun n => f n * f n) (max i j))
  · exact iSup_le fun n => mul_le_mul (le_iSup f n) (le_iSup f n) zero_le zero_le

theorem diskStep_mono {f g : ℕ → ℝ≥0∞} (h : f ≤ g) : diskStep f ≤ diskStep g := by
  intro p
  unfold diskStep
  split_ifs
  · rfl
  · gcongr <;> apply h

theorem diskApprox_zero (n : ℕ) : diskApprox n 0 = 1 := by
  cases n <;> simp [diskApprox, diskStep]

theorem diskApprox_mono : Monotone diskApprox := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro p
    by_cases hp : p = 0
    · subst p; simp [diskApprox_zero]
    · simp [diskApprox, hp]
  | succ n ih => exact diskStep_mono ih

def diskTotal (n : ℕ) : ℝ≥0∞ := ∑' p, diskApprox n p

theorem diskTotal_zero : diskTotal 0 = 1 := by
  simp [diskTotal, diskApprox]

theorem diskTotal_succ (n : ℕ) :
    diskTotal (n + 1) = 1 + (1 / 4) * (diskTotal n * diskTotal n) :=
  diskStep_sum (diskApprox n)

theorem diskTotal_mono : Monotone diskTotal := by
  intro n m hnm
  exact ENNReal.tsum_le_tsum fun p => diskApprox_mono hnm p

theorem diskTotal_le_two (n : ℕ) : diskTotal n ≤ 2 := by
  induction n with
  | zero => rw [diskTotal_zero]; norm_num
  | succ n ih =>
    rw [diskTotal_succ]
    calc
      _ ≤ 1 + (1 / 4) * ((2 : ℝ≥0∞) * 2) := by gcongr
      _ = 2 := by norm_num [ENNReal.inv_mul_cancel]

theorem diskCoeff_sum_eq_iSup : (∑' p, diskCoeff p) = ⨆ n, diskTotal n := by
  exact ennreal_tsum_iSup_nat diskApprox (fun p n m hnm => diskApprox_mono hnm p)

theorem diskTotal_iSup_succ : (⨆ n, diskTotal (n + 1)) = ⨆ n, diskTotal n := by
  apply le_antisymm
  · exact iSup_le fun n => le_iSup diskTotal (n + 1)
  · exact iSup_le fun n => (diskTotal_mono (Nat.le_succ n)).trans
      (le_iSup (fun n => diskTotal (n + 1)) n)

theorem diskTotal_iSup_fixed :
    (⨆ n, diskTotal n) = 1 + (1 / 4) * ((⨆ n, diskTotal n) * (⨆ n, diskTotal n)) := by
  conv_lhs => rw [← diskTotal_iSup_succ]
  simp_rw [diskTotal_succ]
  rw [ennreal_iSup_square_nat diskTotal diskTotal_mono, ENNReal.mul_iSup,
    ENNReal.add_iSup]

theorem diskCoeff_sum : (∑' p, diskCoeff p) = 2 := by
  rw [diskCoeff_sum_eq_iSup]
  have hb : (⨆ n, diskTotal n) ≤ 2 := iSup_le diskTotal_le_two
  have ht : (⨆ n, diskTotal n) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hb
  have h := congrArg ENNReal.toReal diskTotal_iSup_fixed
  have hm : (1 / 4 : ℝ≥0∞) * ((⨆ n, diskTotal n) * (⨆ n, diskTotal n)) ≠ ⊤ := by
    finiteness
  rw [ENNReal.toReal_add (by norm_num) hm] at h
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofNat] at h
  have hr : (⨆ n, diskTotal n).toReal = 2 := by nlinarith [sq_nonneg ((⨆ n, diskTotal n).toReal - 2)]
  apply le_antisymm hb
  apply (ENNReal.toReal_le_toReal (by norm_num) ht).mp
  simp [hr]

def stepIndexEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun x := match x with
    | .inl j => -(j : ℤ) - 2
    | .inr k => (k : ℤ) - 1
  invFun z := if z ≤ -2 then .inl (-z - 2).toNat else .inr (z + 1).toNat
  left_inv x := by
    rcases x with j | k
    · simp only [show -(j : ℤ) - 2 ≤ -2 by omega, ↓reduceIte]
      congr 1
      omega
    · simp only [show ¬((k : ℤ) - 1 ≤ -2) by omega, ↓reduceIte]
      congr 1
      omega
  right_inv z := by
    dsimp
    split_ifs with hz <;> dsimp <;> omega

theorem rawWeight_left (j : ℕ) :
    rawWeight (-(j : ℤ) - 2) = (1 / 4) * diskCoeff j := by
  unfold rawWeight
  rw [if_pos (by omega)]
  congr 2
  omega

theorem rawWeight_right (k : ℕ) :
    rawWeight ((k : ℤ) - 1) =
      (1 / 4) * ∑' l, (nbKernel k l : ℝ≥0∞) * diskCoeff l := by
  unfold rawWeight
  rw [if_neg (by omega)]
  have hk : ((k : ℤ) - 1 + 1).toNat = k := by omega
  simp_rw [hk, coe_nbKernel]

theorem rawWeight_sum : (∑' z : ℤ, rawWeight z) = 1 := by
  rw [← stepIndexEquiv.tsum_eq]
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  change (∑' j : ℕ, rawWeight (-(j : ℤ) - 2)) +
    (∑' k : ℕ, rawWeight ((k : ℤ) - 1)) = 1
  simp_rw [rawWeight_left, rawWeight_right]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, tsum_nbKernel, one_mul]
  rw [diskCoeff_sum]
  norm_num [← add_mul, ← mul_two, mul_assoc, ENNReal.inv_mul_cancel]

end CriticalFK.F10
