import CriticalFK.P07EndpointBounds
import CriticalFK.P07ModeSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open scoped BigOperators

namespace CriticalFK.P200
open CriticalFK.P07 CriticalFK.P07.OU

def eigenError {m : ℕ} (w : ℝ) (a : Fin m → ℝ) (p : ℕ × (Fin m × Bool)) : ℝ :=
  (endpointError_hermitian ((p.1 : ℝ) + 1) w a).eigenvalues p.2

theorem eigenError_small {m : ℕ} {w L : ℝ} (hw : 0 < w) (hL : 16 ≤ L)
    {a : Fin m → ℝ} (ha : SeparatedBands w L a) (p : ℕ × (Fin m × Bool)) :
    |eigenError w a p| ≤ 1 / 4 :=
  (endpoint_spectral_bounds (by linarith [Nat.cast_nonneg (α := ℝ) p.1]) hw hL ha).1 p.2

theorem summable_eigenError {m : ℕ} {w L : ℝ} (hw : 0 < w) (hL : 16 ≤ L)
    {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    Summable (fun p : ℕ × (Fin m × Bool) => ‖eigenError w a p‖) := by
  have hdec : Summable (fun n : ℕ => Real.exp (-((n : ℝ) + 1) * L)) := by
    convert P07.Gaussian.summable_mode_decay (L := L / 2) (by linarith) using 1
    funext n
    congr 1
    ring
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  apply Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (f := fun n : ℕ => 16 * (m : ℝ) * Real.exp (-((n : ℝ) + 1) * L)) _
    (hdec.mul_left (16 * (m : ℝ)))
  intro n
  have hb := (endpoint_spectral_bounds (κ := (n : ℝ) + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) hw hL ha).2.1
  calc
    _ ≤ ∑ _p : Fin m × Bool, 8 * Real.exp (-((n : ℝ) + 1) * L) :=
      Finset.sum_le_sum fun p _ => by simpa only [Real.norm_eq_abs, eigenError] using hb p
    _ = _ := by simp; ring

theorem eigenError_square_sum {m : ℕ} {w L : ℝ} (hw : 0 < w) (hL : 16 ≤ L)
    {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    Summable (fun p : ℕ × (Fin m × Bool) => eigenError w a p ^ 2) ∧
    (∑' p : ℕ × (Fin m × Bool), eigenError w a p ^ 2) ≤
      32 * (m : ℝ) * Real.exp (-2 * L) := by
  have hb (n : ℕ) : (∑ p : Fin m × Bool, eigenError w a (n,p) ^ 2) ≤
      16 * (m : ℝ) * Real.exp (-2 * ((n : ℝ) + 1) * L) :=
    (endpoint_spectral_bounds (κ := (n : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hw hL ha).2.2
  obtain ⟨hs, ht⟩ := P07.Gaussian.mode_trace_bound (K := 16) (by norm_num) (by linarith : 1 ≤ L)
    m (fun n => ∑ p : Fin m × Bool, eigenError w a (n,p) ^ 2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hb
  have hsp : Summable (fun p : ℕ × (Fin m × Bool) => eigenError w a p ^ 2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    exact ⟨fun n => (hasSum_fintype (fun q : Fin m × Bool => eigenError w a (n,q) ^ 2)).summable, by simpa only [tsum_fintype] using hs⟩
  refine ⟨hsp, ?_⟩
  rw [hsp.tsum_prod' fun n =>
    (hasSum_fintype (fun q : Fin m × Bool => eigenError w a (n,q) ^ 2)).summable]
  norm_num only [tsum_fintype, show (2 : ℝ) * 16 = 32 by norm_num] at *
  exact ht

end CriticalFK.P200
