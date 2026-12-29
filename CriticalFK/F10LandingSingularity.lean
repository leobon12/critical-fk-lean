import CriticalFK.F10BarrierIntegral
import IGBlueprint.Lib.ExtMillerWuSum
import Mathlib.Tactic.GCongr

/-! Uniform bounds for the lattice sum near the killed barrier's singularity. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem recordBarrier_sum_le {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hlambda_one : lambda < 1) (N : ℕ) :
    (∑ r ∈ Finset.range N, recordBarrier lambda (r : ℤ)) ≤
      ENNReal.ofReal ((N : ℝ) ^ (1 - lambda) / (1 - lambda)) := by
  simp only [recordBarrier, Int.natCast_nonneg, ↓reduceIte, Int.cast_natCast]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [add_comm] using IGBlueprint.Lib.ExtMillerWu.sum_neg_rpow hlambda hlambda_one N

def landingSingularPart (q : ℤ → ℝ≥0∞) (lambda : ℝ) (s : ℤ) (N : ℕ) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range N, q ((r : ℤ) - s) * recordBarrier lambda (r : ℤ)

theorem landingSingularPart_le (q : ℤ → ℝ≥0∞) {lambda A : ℝ}
    (hlambda : 0 ≤ lambda) (hlambda_one : lambda < 1) (hA : 0 ≤ A)
    (s : ℤ) (N : ℕ) (hq : ∀ r < N, q ((r : ℤ) - s) ≤ ENNReal.ofReal A) :
    landingSingularPart q lambda s N ≤
      ENNReal.ofReal (A * ((N : ℝ) ^ (1 - lambda) / (1 - lambda))) := by
  calc
    _ ≤ ENNReal.ofReal A * ∑ r ∈ Finset.range N, recordBarrier lambda (r : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r hr => mul_le_mul_left
        (hq r (Finset.mem_range.mp hr)) _
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal ((N : ℝ) ^ (1 - lambda) / (1 - lambda)) := by
      gcongr
      exact recordBarrier_sum_le hlambda hlambda_one N
    _ = _ := (ENNReal.ofReal_mul hA).symm

theorem scaled_landingSingularPart_le (q : ℤ → ℝ≥0∞) {lambda C L : ℝ}
    (hlambda : 0 ≤ lambda) (hlambda_one : lambda < 1) (hC : 0 ≤ C) (hL : 0 < L)
    {s : ℤ} (hs : 1 ≤ s) (N : ℕ)
    (hq : ∀ r < N, q ((r : ℤ) - s) ≤ ENNReal.ofReal (C * L / (s : ℝ) ^ 2)) :
    ENNReal.ofReal ((s : ℝ) / L) * landingSingularPart q lambda s N /
        recordBarrier lambda s ≤
      ENNReal.ofReal ((C * 2 ^ lambda / (1 - lambda)) *
        ((N : ℝ) / (s : ℝ)) ^ (1 - lambda)) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsp : (0 : ℝ) < s := by linarith
  have hhp : 0 < 1 + (s : ℝ) := by linarith
  have hp : 0 < 1 - lambda := by linarith
  calc
    _ ≤ ENNReal.ofReal ((s : ℝ) / L) *
        ENNReal.ofReal ((C * L / (s : ℝ) ^ 2) *
          ((N : ℝ) ^ (1 - lambda) / (1 - lambda))) / recordBarrier lambda s := by
      gcongr
      exact landingSingularPart_le q hlambda hlambda_one (by positivity) s N hq
    _ = ENNReal.ofReal (((s : ℝ) / L) *
        ((C * L / (s : ℝ) ^ 2) * ((N : ℝ) ^ (1 - lambda) / (1 - lambda))) *
          (1 + (s : ℝ)) ^ lambda) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      simp only [recordBarrier, show 0 ≤ s by omega, ↓reduceIte]
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hhp _),
        Real.rpow_neg hhp.le, div_inv_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh : (1 + (s : ℝ)) ^ lambda ≤ 2 ^ lambda * (s : ℝ) ^ lambda := by
        rw [← Real.mul_rpow (by norm_num) hsp.le]
        exact Real.rpow_le_rpow hhp.le (by linarith) hlambda
      calc
        _ ≤ ((s : ℝ) / L) * ((C * L / (s : ℝ) ^ 2) *
            ((N : ℝ) ^ (1 - lambda) / (1 - lambda))) *
              (2 ^ lambda * (s : ℝ) ^ lambda) := by gcongr
        _ = _ := by
          rw [Real.div_rpow (Nat.cast_nonneg N) hsp.le]
          have hexp : (s : ℝ) ^ (1 - lambda) = (s : ℝ) / (s : ℝ) ^ lambda := by
            rw [Real.rpow_sub hsp, Real.rpow_one]
          rw [hexp]
          field_simp

#print axioms IGBlueprint.Lib.ExtMillerWu.sum_neg_rpow
end CriticalFK.F10
