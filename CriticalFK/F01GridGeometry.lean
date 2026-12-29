import CriticalFK.F01Rectangles

/-! Uniform rectangular subdivisions and a bound on each cell's diameter. -/
noncomputable section
open Set Metric

namespace CriticalFK.F01

def gridPoint (a b : ℝ) (n i : ℕ) : ℝ := a + (i : ℝ) * ((b - a) / n)

theorem gridPoint_zero (a b : ℝ) (n : ℕ) : gridPoint a b n 0 = a := by simp [gridPoint]

theorem gridPoint_end (a b : ℝ) {n : ℕ} (hn : 0 < n) : gridPoint a b n n = b := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [gridPoint]
  field_simp
  <;> ring

theorem gridPoint_strictMono {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    StrictMono (gridPoint a b n) := by
  have hd : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) (by exact_mod_cast hn)
  intro i j hij
  have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  change a + (i : ℝ) * ((b - a) / n) < a + (j : ℝ) * ((b - a) / n)
  linarith [mul_lt_mul_of_pos_right hijR hd]

theorem gridPoint_step (a b : ℝ) (n i : ℕ) :
    gridPoint a b n (i + 1) - gridPoint a b n i = (b - a) / n := by
  simp only [gridPoint, Nat.cast_add, Nat.cast_one]
  ring

theorem gridPoint_mem {a b : ℝ} (hab : a < b) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    gridPoint a b n i ∈ Icc a b := by
  have hm := (gridPoint_strictMono hab hn).monotone
  constructor
  · simpa only [gridPoint_zero] using hm (Nat.zero_le i)
  · simpa only [gridPoint_end a b hn] using hm hi

theorem closedRect_subset_ball_corner {a b c d δ : ℝ} (hδ : (b - a) + (d - c) < δ) :
    closedRect a b c d ⊆ ball (⟨a, c⟩ : ℂ) δ := by
  intro z hz
  rw [mem_ball, dist_eq_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (z - (⟨a, c⟩ : ℂ))
  change ‖z - (⟨a, c⟩ : ℂ)‖ ≤ |z.re - a| + |z.im - c| at hn
  rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hz.2.2.1)] at hn
  have hr := hz.2.1
  have hi := hz.2.2.2
  linarith

theorem exists_grid_size {a b c d δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ (b - a) / n + (d - c) / n < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (((b - a) + (d - c)) / δ))
  have hnR : 0 < (n : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn)
  have hratio : ((b - a) + (d - c)) / δ < n := (le_max_right _ _).trans_lt hn
  refine ⟨n, by exact_mod_cast hnR, ?_⟩
  rw [← add_div, div_lt_iff₀ hnR]
  simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hratio

end CriticalFK.F01
