import CriticalFK.F06GridBuffers

/-! # Quantitative estimates for buffered rectangular meshes -/

namespace CriticalFK.F06.Grid

open Set Function Metric Topology MoT.Top.Moore

theorem dist_closedRect_le {x₀ x₁ y₀ y₁ : ℝ} {z w : ℂ}
    (hz : z ∈ closedRect x₀ x₁ y₀ y₁) (hw : w ∈ closedRect x₀ x₁ y₀ y₁) :
    dist z w ≤ (x₁-x₀)+(y₁-y₀) := by
  have hr : |z.re-w.re| ≤ x₁-x₀ := abs_le.2 ⟨by linarith [hz.1.1,hw.1.2],
    by linarith [hz.1.2,hw.1.1]⟩
  have hi : |z.im-w.im| ≤ y₁-y₀ := abs_le.2 ⟨by linarith [hz.2.1,hw.2.2],
    by linarith [hz.2.2,hw.2.1]⟩
  have hb := Complex.norm_le_abs_re_add_abs_im (z-w)
  simp only [Complex.sub_re,Complex.sub_im] at hb
  rw [dist_eq_norm]
  linarith

theorem expanded_cell_diameter {n : ℕ} (a h r : ℝ) (c : Cell n) {z w : ℂ}
    (hz : z ∈ closedRect (a+h*(c.1 : ℕ)-r) (a+h*((c.1 : ℕ)+1)+r)
      (a+h*(c.2 : ℕ)-r) (a+h*((c.2 : ℕ)+1)+r))
    (hw : w ∈ closedRect (a+h*(c.1 : ℕ)-r) (a+h*((c.1 : ℕ)+1)+r)
      (a+h*(c.2 : ℕ)-r) (a+h*((c.2 : ℕ)+1)+r)) :
    dist z w ≤ 2*h+4*r := by
  have := dist_closedRect_le hz hw
  linarith

theorem expanded_cell_within {n : ℕ} {R h r : ℝ} (hh : 0 < h)
    (hscale : h*n = 2*R) (hr : r < 1) (c : Cell n) :
    closedRect (-R+h*(c.1 : ℕ)-r) (-R+h*((c.1 : ℕ)+1)+r)
      (-R+h*(c.2 : ℕ)-r) (-R+h*((c.2 : ℕ)+1)+r) ⊆
      closedRect (-R-1) (R+1) (-R-1) (R+1) := by
  intro z hz
  have h1 : (c.1 : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt c.1.isLt
  have h2 : (c.2 : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt c.2.isLt
  have h01 : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
  have h02 : (0 : ℝ) ≤ c.2 := Nat.cast_nonneg _
  change (_ ≤ z.re ∧ z.re ≤ _) ∧ (_ ≤ z.im ∧ z.im ≤ _)
  constructor <;> constructor <;> nlinarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

theorem innerRect_contains_core {n : ℕ} {R h r : ℝ}
    (hscale : h*n = 2*R) (hr : r < 1) :
    openRect (-R+1) (R-1) (-R+1) (R-1) ⊆ innerRect n (-R) h r := by
  intro z hz
  change (_ < z.re ∧ z.re < _) ∧ (_ < z.im ∧ z.im < _)
  constructor <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

theorem exists_grid_scale {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ h : ℝ, 0 < h ∧ h < η ∧ h*n = 2*R := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (2*R/η))
  have hn2 : (2 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2' : 2 < n := by exact_mod_cast hn2
  refine ⟨n,by omega,2*R/n,div_pos (by positivity) hn0,?_,?_⟩
  · apply (div_lt_iff₀ hn0).2
    have := (div_lt_iff₀ hη).1 ((le_max_right _ _).trans_lt hn)
    nlinarith
  · exact div_mul_cancel₀ _ hn0.ne'

end CriticalFK.F06.Grid
