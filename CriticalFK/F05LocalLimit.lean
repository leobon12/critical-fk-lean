import CriticalFK.F05Inversion

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F05

theorem uniform_local_limit_of_L1 (p : ℕ → PMF ℤ) (a : ℕ → ℝ)
    (b : ℕ → ℤ) (d : ℤ) (g : ℝ → ℝ) (f : ℝ → ℂ)
    (hd : 0 < d) (ha : ∀ n, 0 < a n) (hp : ∀ n, OnLattice (p n) (b n) d)
    (hf : Integrable f) (hinv : ∀ x, inverseFourier f x = (g x : ℂ))
    (hL1 : Tendsto (fun n => ∫ u : ℝ,
      ‖truncatedCharacteristic (p n) (a n) d u - f u‖) atTop (𝓝 0)) :
    UniformLocalLimit p a b d g := by
  intro ε hε
  have hC : Tendsto (fun n => (2 * Real.pi)⁻¹ * ∫ u : ℝ,
      ‖truncatedCharacteristic (p n) (a n) d u - f u‖) atTop (𝓝 0) := by
    simpa using hL1.const_mul (2 * Real.pi)⁻¹
  filter_upwards [(tendsto_order.1 hC).2 ε hε] with n hn
  intro k hk
  have hb := inverseFourier_sub_le (integrable_truncatedCharacteristic (p n) (a n) d)
    hf ((k : ℝ) / a n)
  rw [lattice_fourier_inversion (p n) (b n) d (a n) hd (ha n) (hp n) k hk,
    hinv] at hb
  have hb' : |a n / d * atom (p n) k - g ((k : ℝ) / a n)| ≤
      (2 * Real.pi)⁻¹ * ∫ u : ℝ,
        ‖truncatedCharacteristic (p n) (a n) d u - f u‖ := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hb
  exact hb'.trans_lt hn

theorem uniform_local_limit_of_domination (p : ℕ → PMF ℤ) (a : ℕ → ℝ)
    (b : ℕ → ℤ) (d : ℤ) (g : ℝ → ℝ) (f : ℝ → ℂ) (G : ℝ → ℝ)
    (hd : 0 < d) (ha : ∀ n, 0 < a n) (hp : ∀ n, OnLattice (p n) (b n) d)
    (hf : Integrable f) (hinv : ∀ x, inverseFourier f x = (g x : ℂ))
    (hG : Integrable G)
    (hbound : ∀ n, ∀ᵐ u : ℝ, ‖truncatedCharacteristic (p n) (a n) d u‖ ≤ G u)
    (hlim : ∀ᵐ u : ℝ, Tendsto (fun n =>
      truncatedCharacteristic (p n) (a n) d u) atTop (𝓝 (f u))) :
    UniformLocalLimit p a b d g := by
  apply uniform_local_limit_of_L1 p a b d g f hd ha hp hf hinv
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n u => ‖truncatedCharacteristic (p n) (a n) d u - f u‖)
    (f := fun _ : ℝ => (0 : ℝ)) (fun u => G u + ‖f u‖)
    (fun n => ((integrable_truncatedCharacteristic (p n) (a n) d).sub hf).norm.aestronglyMeasurable)
    (hG.add hf.norm) ?_ ?_
  · simpa only [integral_zero] using h
  · intro n
    filter_upwards [hbound n] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add hu le_rfl)
  · filter_upwards [hlim] with u hu
    simpa using (hu.sub (tendsto_const_nhds (x := f u))).norm

#print axioms uniform_local_limit_of_L1
#print axioms uniform_local_limit_of_domination

end CriticalFK.F05
