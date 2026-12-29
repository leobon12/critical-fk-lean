import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! P288, 6: a bounded smooth function which is `y ^ (-1/8)` on `[m, ∞)`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace CriticalFK.P288.Cut

theorem bdd_of_tail {F : ℝ → ℝ} (hF : Continuous F) {a b C : ℝ} (h0 : ∀ y ≤ a, F y = 0) (h1 : ∀ y, b ≤ y → |F y| ≤ C) : ∃ C', ∀ y, |F y| ≤ C' := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max D (max C 0), fun y => ?_⟩
  rcases le_total y a with h | h
  · rw [h0 y h, abs_zero]; exact (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total b y with h' | h'
  · exact (h1 y h').trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD y ⟨h, h'⟩).trans (le_max_left _ _)

theorem rpow_bdd {m p : ℝ} (hm : 0 < m) (hp : p ≤ 0) {y : ℝ} (hy : m ≤ y) : |y ^ p| ≤ m ^ p := by
  rw [abs_of_pos (Real.rpow_pos_of_pos (hm.trans_le hy) p)]
  exact Real.rpow_le_rpow_of_nonpos hm hy hp

/-- **The cut power.** -/
theorem exists_cut {m : ℝ} (hm : 0 < m) : ∃ h h1 h2 h3 : ℝ → ℝ, ∃ C : ℝ, (∀ y, HasDerivAt h (h1 y) y) ∧ (∀ y, HasDerivAt h1 (h2 y) y) ∧
    (∀ y, HasDerivAt h2 (h3 y) y) ∧ Continuous h3 ∧ (∀ y, |h y| ≤ C) ∧ (∀ y, |h1 y| ≤ C) ∧ (∀ y, |h2 y| ≤ C) ∧ (∀ y, |h3 y| ≤ C) ∧ (∀ y, 0 ≤ h y) ∧
    ∀ y, m ≤ y → h y = y ^ (-(1 / 8) : ℝ) ∧ h1 y = -(1 / 8) * y ^ (-(9 / 8) : ℝ) ∧ h2 y = 9 / 64 * y ^ (-(17 / 8) : ℝ) := by
  set χ : ℝ → ℝ := fun y => Real.smoothTransition ((y - m / 4) / (m / 4)) with hχ
  set h : ℝ → ℝ := fun y => χ y * y ^ (-(1 / 8) : ℝ) with hh
  have hχ0 : ∀ y ≤ m / 4, χ y = 0 := fun y hy => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ y, m / 2 ≤ y → χ y = 1 := fun y hy => Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hχd : ContDiff ℝ 3 χ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hd : ContDiff ℝ 3 h := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    rcases lt_or_ge y (m / 4) with hy | hy
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hy] with x hx
      simp [hh, hχ0 x (le_of_lt hx)]
    · exact hχd.contDiffAt.mul (Real.contDiffAt_rpow_const_of_ne (by linarith [show 0 < y by linarith]))
  have hd1 : ContDiff ℝ 2 (deriv h) := ((contDiff_succ_iff_deriv (n := 2)).1 (by exact_mod_cast hd)).2.2
  have hd2 : ContDiff ℝ 1 (deriv (deriv h)) := ((contDiff_succ_iff_deriv (n := 1)).1 (by exact_mod_cast hd1)).2.2
  have hd3 : Continuous (deriv (deriv (deriv h))) := hd2.continuous_deriv (by norm_num)
  have t0 : ∀ y, m / 2 ≤ y → h y = y ^ (-(1 / 8) : ℝ) := fun y hy => by simp [hh, hχ1 y hy]
  have step : ∀ (f : ℝ → ℝ) (a p : ℝ), (∀ y, m / 2 < y → f y = a * y ^ p) → ∀ y, m / 2 < y → deriv f y = a * p * y ^ (p - 1) := by
    intro f a p hf y hy
    have h1 : HasDerivAt (fun y : ℝ => a * y ^ p) (a * (p * y ^ (p - 1))) y := (Real.hasDerivAt_rpow_const (Or.inl (by linarith))).const_mul a
    rw [Filter.EventuallyEq.deriv_eq (f := fun y : ℝ => a * y ^ p) (by filter_upwards [Ioi_mem_nhds hy] with x hx; exact hf x hx), h1.deriv]
    ring
  have t1 : ∀ y, m / 2 < y → deriv h y = -(1 / 8) * y ^ (-(9 / 8) : ℝ) := fun y hy => by
    rw [step h 1 (-(1 / 8)) (fun y hy => by rw [t0 y hy.le, one_mul]) y hy]; norm_num
  have t2 : ∀ y, m / 2 < y → deriv (deriv h) y = 9 / 64 * y ^ (-(17 / 8) : ℝ) := fun y hy => by
    rw [step _ _ _ t1 y hy]; norm_num
  have t3 : ∀ y, m / 2 < y → deriv (deriv (deriv h)) y = -(153 / 512) * y ^ (-(25 / 8) : ℝ) := fun y hy => by
    rw [step _ _ _ t2 y hy]; norm_num
  have zstep : ∀ f : ℝ → ℝ, (∀ y, y < m / 4 → f y = 0) → ∀ y, y < m / 4 → deriv f y = 0 := by
    intro f hf y hy
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)) (by filter_upwards [Iio_mem_nhds hy] with x hx; exact hf x hx), deriv_const]
  have z0 : ∀ y, y < m / 4 → h y = 0 := fun y hy => by simp [hh, hχ0 y hy.le]
  have z1 := zstep _ z0
  have z2 := zstep _ z1
  have z3 := zstep _ z2
  have hb : ∀ (F : ℝ → ℝ) (a p : ℝ), Continuous F → (∀ y, y < m / 4 → F y = 0) → p ≤ 0 → (∀ y, m / 2 < y → F y = a * y ^ p) → ∃ C, ∀ y, |F y| ≤ C := by
    intro F a p hF h0 hp h1
    refine bdd_of_tail hF (a := m / 8) (b := m) (C := |a| * m ^ p) (fun y hy => h0 y (by linarith)) fun y hy => ?_
    rw [h1 y (by linarith), abs_mul]
    exact mul_le_mul_of_nonneg_left (rpow_bdd hm hp hy) (abs_nonneg _)
  obtain ⟨C0, c0⟩ := hb h 1 (-(1 / 8)) hd.continuous z0 (by norm_num) fun y hy => by rw [t0 y hy.le, one_mul]
  obtain ⟨C1, c1⟩ := hb _ _ _ hd1.continuous z1 (by norm_num) t1
  obtain ⟨C2, c2⟩ := hb _ _ _ hd2.continuous z2 (by norm_num) t2
  obtain ⟨C3, c3⟩ := hb _ _ _ hd3 z3 (by norm_num) t3
  refine ⟨h, deriv h, deriv (deriv h), deriv (deriv (deriv h)), max (max C0 C1) (max C2 C3),
    fun y => (hd.differentiable (by norm_num) y).hasDerivAt, fun y => (hd1.differentiable (by norm_num) y).hasDerivAt,
    fun y => (hd2.differentiable (by norm_num) y).hasDerivAt, hd3, fun y => (c0 y).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun y => (c1 y).trans ((le_max_right _ _).trans (le_max_left _ _)), fun y => (c2 y).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun y => (c3 y).trans ((le_max_right _ _).trans (le_max_right _ _)), fun y => ?_,
    fun y hy => ⟨t0 y (by linarith), t1 y (by linarith), t2 y (by linarith)⟩⟩
  rcases lt_or_ge y (m / 4) with hy | hy
  · rw [z0 y hy]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.rpow_nonneg (by linarith) _)

end CriticalFK.P288.Cut
