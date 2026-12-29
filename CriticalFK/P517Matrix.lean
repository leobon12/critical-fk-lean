import CriticalFK.S16DefsDistortion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The deterministic quarter-turn rigidity in U8.5d. -/
noncomputable section
open scoped Matrix
namespace CriticalFK.P517

theorem quarterTurn_rigidity (T : Matrix (Fin 2) (Fin 2) ℝ)
    (hs : T.transpose = T) (hd : T.det = 1)
    (hp : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i, v i * (T.mulVec v) i)
    (hr : S16.quarterTurn.transpose * T * S16.quarterTurn = T) : T = 1 := by
  have hs01 : T 1 0 = T 0 1 := congrFun (congrFun hs 0) 1
  have hr00 := congrFun (congrFun hr 0) 0
  have hr01 := congrFun (congrFun hr 0) 1
  simp [S16.quarterTurn, Matrix.mul_apply, Fin.sum_univ_two] at hr00 hr01
  have h01 : T 0 1 = 0 := by linarith
  have h10 : T 1 0 = 0 := by linarith
  have hpos := hp ![1, 0] (by intro h; have := congrFun h 0; simpa using this)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hpos
  rw [Matrix.det_fin_two] at hd
  have h00 : T 0 0 = 1 := by nlinarith
  have h11 : T 1 1 = 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

end CriticalFK.P517
