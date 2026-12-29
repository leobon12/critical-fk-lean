import CriticalFK.F05LocalLimit

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F05

lemma volumeScale_pos (p : ℕ) (hp : 2 ≤ p) : 0 < volumeScale p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  unfold volumeScale
  exact div_pos (sq_pos_of_pos (Real.log_pos hp')) (sq_pos_of_pos (by linarith))

/-- Fourier assembly for (3.8), reindexed by `p+2` to avoid `log 0` and `log 1`.
The model-dependent frequency estimate and the inverse-transform identity for
the inverse-exponential density remain explicit hypotheses. -/
theorem volume_parity_local_limit_of_L1 (p : ℕ → PMF ℤ) (f : ℝ → ℂ)
    (hp : ∀ n, OnLattice (p (n + 2)) (n + 2) 2)
    (hf : Integrable f) (hinv : ∀ x, inverseFourier f x = (volumeDensity x : ℂ))
    (hL1 : Tendsto (fun n => ∫ u : ℝ,
      ‖truncatedCharacteristic (p (n + 2)) (volumeScale (n + 2))⁻¹ 2 u - f u‖)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℤ,
      (∃ z : ℤ, j = (n + 2 : ℕ) + 2 * z) →
      |atom (p (n + 2)) j / (2 * volumeScale (n + 2)) -
        volumeDensity (volumeScale (n + 2) * j)| < ε := by
  have h := uniform_local_limit_of_L1 (fun n => p (n + 2))
    (fun n => (volumeScale (n + 2))⁻¹) (fun n => (n + 2 : ℤ)) 2 volumeDensity f
    (by norm_num) (fun n => inv_pos.mpr (volumeScale_pos (n + 2) (by omega))) hp hf hinv hL1
  intro ε hε
  filter_upwards [h ε hε] with n hn
  intro j hj
  have hh := hn j (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hj)
  have hid : (volumeScale (n + 2))⁻¹ / (2 : ℤ) * atom (p (n + 2)) j =
      atom (p (n + 2)) j / (2 * volumeScale (n + 2)) := by push_cast; ring
  rw [div_inv_eq_mul, mul_comm (j : ℝ) (volumeScale (n + 2)), hid] at hh
  exact hh

#print axioms volume_parity_local_limit_of_L1

end CriticalFK.F05
