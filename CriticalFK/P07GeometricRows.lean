import CriticalFK.P07Definitions
import CriticalFK.P07OUKernel
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
open scoped BigOperators

namespace CriticalFK.P07.OU

theorem band_distance {m : ℕ} {w L : ℝ} {a : Fin m → ℝ}
    (hw : 0 ≤ w) (h : SeparatedBands w L a) {i j : Fin m} (hij : i < j) :
    ((j.val - i.val : ℕ) : ℝ) * L ≤ a j - a i - w := by
  have hmono : Monotone (fun i : Fin m => a i - (i.val : ℝ) * (w + L)) := by
    cases m with
    | zero => exact fun i => Fin.elim0 i
    | succ m =>
      apply Fin.monotone_iff_le_succ.mpr
      intro k
      have hk := h k.castSucc k.succ (by simp)
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith
  have he := hmono hij.le
  have hj : i.val ≤ j.val := hij.le
  have hd : (1 : ℝ) ≤ (j.val : ℝ) - i.val := by
    have hd' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    linarith
  rw [Nat.cast_sub hj]
  nlinarith

theorem geometric_tail {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun k : ℕ => ρ ^ (k + 1)) (ρ / (1 - ρ)) := by
  simpa only [pow_succ, div_eq_mul_inv, mul_comm] using
    (hasSum_geometric_of_lt_one hρ hρ1).mul_left ρ

theorem left_geometric_row {m : ℕ} (i : Fin m) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑ j : {j : Fin m // j < i}, ρ ^ (i.val - j.val.val)) ≤ ρ / (1 - ρ) := by
  let f : {j : Fin m // j < i} → ℕ := fun j => i.val - j.val.val - 1
  have hf : Function.Injective f := by
    intro j k he
    apply Subtype.ext
    apply Fin.ext
    dsimp [f] at he
    have hj := j.property
    have hk := k.property
    change j.val.val < i.val at hj
    change k.val.val < i.val at hk
    omega
  have hh := tsum_comp_le_tsum_of_inj (geometric_tail hρ hρ1).summable
    (fun k => pow_nonneg hρ (k + 1)) hf
  rw [(geometric_tail hρ hρ1).tsum_eq, tsum_fintype] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hj := j.property
  change j.val.val < i.val at hj
  dsimp [Function.comp_def, f]
  omega

theorem right_geometric_row {m : ℕ} (i : Fin m) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑ j : {j : Fin m // i < j}, ρ ^ (j.val.val - i.val)) ≤ ρ / (1 - ρ) := by
  let f : {j : Fin m // i < j} → ℕ := fun j => j.val.val - i.val - 1
  have hf : Function.Injective f := by
    intro j k he
    apply Subtype.ext
    apply Fin.ext
    dsimp [f] at he
    have hj := j.property
    have hk := k.property
    change i.val < j.val.val at hj
    change i.val < k.val.val at hk
    omega
  have hh := tsum_comp_le_tsum_of_inj (geometric_tail hρ hρ1).summable
    (fun k => pow_nonneg hρ (k + 1)) hf
  rw [(geometric_tail hρ hρ1).tsum_eq, tsum_fintype] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hj := j.property
  change i.val < j.val.val at hj
  dsimp [Function.comp_def, f]
  omega

theorem off_diagonal_geometric_row {m : ℕ} (i : Fin m) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑ j : Fin m, if i = j then 0 else ρ ^ (i.val - j.val + (j.val - i.val))) ≤
      2 * (ρ / (1 - ρ)) := by
  classical
  have he : (∑ j : Fin m, if i = j then 0 else ρ ^ (i.val - j.val + (j.val - i.val))) =
      (∑ j : {j : Fin m // j < i}, ρ ^ (i.val - j.val.val)) +
      (∑ j : {j : Fin m // i < j}, ρ ^ (j.val.val - i.val)) := by
    rw [← Finset.sum_subtype (p := fun j : Fin m => j < i)
        (Finset.univ.filter (· < i)) (by simp) (fun j => ρ ^ (i.val - j.val)),
      ← Finset.sum_subtype (p := fun j : Fin m => i < j)
        (Finset.univ.filter (i < ·)) (by simp) (fun j => ρ ^ (j.val - i.val)),
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, hij, not_lt_of_ge hij.le, Nat.sub_eq_zero_of_le hij.le]
    · simp
    · simp [hji.ne', hji, not_lt_of_ge hji.le, Nat.sub_eq_zero_of_le hji.le]
  rw [he]
  linarith [left_geometric_row i hρ hρ1, right_geometric_row i hρ hρ1]

end CriticalFK.P07.OU
