import CriticalFK.F10Definitions
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-! Geometry of the separated record bands. -/
noncomputable section
namespace CriticalFK.F10

theorem depthGap_zero {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (hi : i.val = 0) :
    depthGap x i = x i := by simp [depthGap, hi]

theorem depthGap_adjacent {m : ℕ} (x : Fin m → ℝ) (i j : Fin m)
    (hij : j.val = i.val + 1) : depthGap x j = x j - x i := by
  have hj : 0 < j.val := by omega
  simp only [depthGap, dif_pos hj]
  congr 2
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem separatedDepths_adjacent {m : ℕ} {x w : Fin m → ℝ}
    (hs : SeparatedDepths x w) (i j : Fin m) (hij : j.val = i.val + 1) :
    4 * w i ≤ x j - x i ∧ 4 * w j ≤ x j - x i := by
  have hj : 0 < j.val := by omega
  have hprev : (⟨j.val - 1, by omega⟩ : Fin m) = i := by apply Fin.ext; simp; omega
  have h := hs.2 j hj
  rw [hprev, depthGap_adjacent x i j hij] at h
  exact ⟨h, by simpa only [depthGap_adjacent x i j hij] using hs.1 j⟩

theorem separatedDepths_disjoint {m : ℕ} {x w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (hs : SeparatedDepths x w) :
    ∀ i j, i < j → x i + w i < x j - w j := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    have hadj : ∀ i : Fin m, x i.castSucc + w i.castSucc < x i.succ - w i.succ := by
      intro i
      obtain ⟨h1, h2⟩ := separatedDepths_adjacent hs i.castSucc i.succ rfl
      have hp := hw i.castSucc
      linarith
    have hmono : StrictMono (fun i : Fin (m + 1) => x i - w i) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have h := hadj i
      have hp := hw i.castSucc
      linarith
    intro i j hij
    let k : Fin m := ⟨i.val, by have := j.isLt; have := Fin.lt_def.mp hij; omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hk : k.succ ≤ j := by
      apply Fin.le_def.mpr
      have := Fin.lt_def.mp hij
      dsimp [k]
      omega
    have hh : x i + w i < x k.succ - w k.succ := by simpa only [hi] using hadj k
    exact hh.trans_le (hmono.monotone hk)

end CriticalFK.F10
