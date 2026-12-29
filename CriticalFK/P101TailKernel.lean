import CriticalFK.S05Statements5
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! P101: the averaging kernel of `S05DefsTransfer` is smooth with compact support. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CriticalFK.P101
open CriticalFK.S05

theorem smoothBump_eq (x : ℝ) : smoothBump x = expNegInvGlue x * expNegInvGlue (1 - x) := by
  unfold smoothBump expNegInvGlue
  by_cases h0 : x ≤ 0
  · simp [h0, not_lt.2 h0]
  by_cases h1 : 1 - x ≤ 0
  · have : ¬ x < 1 := by linarith
    simp [h1, this]
  have h0' : 0 < x := not_le.1 h0
  have h1' : 0 < 1 - x := not_le.1 h1
  rw [if_pos ⟨h0', by linarith⟩, if_neg h0, if_neg h1, ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem smoothBump_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothBump := by
  rw [show smoothBump = fun x => expNegInvGlue x * expNegInvGlue (1 - x) from funext smoothBump_eq]
  exact expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem TailKernelRegularity_of : CriticalFK.S05.TailKernelRegularity := by
  intro v hv
  have e : tailKernel v = fun y => v / (∫ x, smoothBump x) * smoothBump (v * (y - v) + 2) := by
    funext y; simp [tailKernel, hv]
  constructor
  · rw [e]
    exact contDiff_const.mul (smoothBump_smooth.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const))
  · refine HasCompactSupport.intro (isCompact_Icc (a := v - 2 / v) (b := v - 1 / v)) fun y hy => ?_
    rw [e]
    have : v * (y - v) + 2 ∉ Ioo (0 : ℝ) 1 := by
      refine fun h => hy ⟨?_, ?_⟩
      · have h1 : v * (2 / v) = 2 := by field_simp
        nlinarith [h.1]
      · have h1 : v * (1 / v) = 1 := by field_simp
        nlinarith [h.2]
    simp only [smoothBump, if_neg this, mul_zero]

end CriticalFK.P101
#print axioms CriticalFK.P101.TailKernelRegularity_of
