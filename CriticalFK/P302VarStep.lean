import QuantumZipper.Proofs.RS.TraceMain
import QuantumZipper.Proofs.RS.KoebeLoewnerTime

/-!
# P302, the inverse Loewner maps at neighbouring times and heights

`F t y = f̂_t(iy)`; a step in time by at most `y²` and a step from `y` to `y/2` cost `y|f̂_t'(iy)|` up to a power of
`1 + (ΔW/y)²`. The derivative may be taken at either of the two times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology QuantumZipper QuantumZipper.RS

namespace CriticalFK.P302

/-- `f̂_t(iy)` -/
def tip (W : ℝ → ℝ) (t y : ℝ) : ℂ := fwdMapInv W t (y * Complex.I)

/-- `y |f̂_t'(iy)|` -/
def siz (W : ℝ → ℝ) (t y : ℝ) : ℝ := y * ‖deriv (fwdMapInv W t) (y * Complex.I)‖

theorem siz_nonneg (W : ℝ → ℝ) (t : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ siz W t y := by unfold siz; positivity

/-- The horizontal step at one time, and the comparison of the derivatives. -/
theorem horizontal : ∃ A : ℝ, 1 ≤ A ∧ ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 → ∀ t y Δ : ℝ, 0 ≤ t → 0 < y →
    ‖tip W t y - fwdMapInv W t (y * Complex.I - (Δ : ℂ))‖ ≤ A * (1 + (Δ / y) ^ 2) ^ A * siz W t y ∧
    siz W t y ≤ A * (1 + (Δ / y) ^ 2) ^ A * (y * ‖deriv (fwdMapInv W t) (y * Complex.I - (Δ : ℂ))‖) ∧
    ‖deriv (fwdMapInv W t) (y * Complex.I - (Δ : ℂ))‖ * y ≤ A * (1 + (Δ / y) ^ 2) ^ A * siz W t y := by
  obtain ⟨A, hA, hdist⟩ := kd_distortion
  refine ⟨A + 1, by linarith, fun W hW hW0 t y Δ ht hy => ?_⟩
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hd := differentiableOn_fwdMapInv hW hW0 ht
  have hi := injOn_fwdMapInv hW hW0 ht
  have hX : (1 : ℝ) ≤ 1 + (Δ / y) ^ 2 := by nlinarith [sq_nonneg (Δ / y)]
  have hXA : (1 + (Δ / y) ^ 2) ^ A ≤ (1 + (Δ / y) ^ 2) ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  set D := ‖deriv (fwdMapInv W t) (y * Complex.I)‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hz' : (y : ℂ) * (((-(Δ / y) : ℝ) : ℂ) + Complex.I) = y * Complex.I - (Δ : ℂ) := by
    push_cast; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · clear hz'
    set S : Set ℂ := segment ℝ ((y : ℂ) * Complex.I - (Δ : ℂ)) (y * Complex.I)
    have hSm : ∀ z ∈ S, ∃ x : ℝ, |x| ≤ |Δ| ∧ z = (x : ℂ) + y * Complex.I := by
      rintro z ⟨p, q, hp, hq, hpq, rfl⟩
      refine ⟨-(p * Δ), ?_, ?_⟩
      · rw [abs_neg, abs_mul, abs_of_nonneg hp]
        nlinarith [abs_nonneg Δ]
      · have hq' : (q : ℂ) = 1 - p := by rw [eq_sub_iff_add_eq', ← Complex.ofReal_add, hpq, Complex.ofReal_one]
        simp only [Complex.real_smul, hq']
        push_cast; ring
    have hder : ∀ z ∈ S, ‖deriv (fwdMapInv W t) z‖ ≤ A * (1 + (Δ / y) ^ 2) ^ A * D := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hSm z hz
      have hz' : (x : ℂ) + y * Complex.I = (y : ℂ) * (((x / y : ℝ) : ℂ) + Complex.I) := by
        push_cast; field_simp
      rw [hz']
      refine ((hdist _ hd hi y hy (x / y)).2.1).trans ?_
      have : (x / y) ^ 2 ≤ (Δ / y) ^ 2 := by
        rw [div_pow, div_pow]; exact div_le_div_of_nonneg_right (sq_le_sq.2 hx) (by positivity)
      gcongr
    have hmv := (convex_segment ((y : ℂ) * Complex.I - (Δ : ℂ)) (y * Complex.I)).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := fwdMapInv W t) (fun z hz => by
        obtain ⟨x, -, rfl⟩ := hSm z hz
        exact differentiableAt_fwdMapInv hW hW0 ht (show 0 < ((x : ℂ) + y * Complex.I).im by simp [hy]))
      hder (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at hmv
    have hΔ : |Δ| ≤ y * (1 + (Δ / y) ^ 2) := by
      have h1 : |Δ| = y * |Δ / y| := by rw [abs_div, abs_of_pos hy]; field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ hy.le
      rw [← sq_abs (Δ / y)]
      nlinarith [sq_nonneg (|Δ / y| - 1), abs_nonneg (Δ / y)]
    refine hmv.trans ?_
    calc A * (1 + (Δ / y) ^ 2) ^ A * D * |Δ| ≤ A * (1 + (Δ / y) ^ 2) ^ A * D * (y * (1 + (Δ / y) ^ 2)) := by gcongr
      _ = A * (1 + (Δ / y) ^ 2) ^ (A + 1) * (y * D) := by rw [Real.rpow_add_one (by positivity)]; ring
      _ ≤ (A + 1) * (1 + (Δ / y) ^ 2) ^ (A + 1) * (y * D) := by gcongr; linarith
  · have h1 := (hdist _ hd hi y hy (-(Δ / y))).2.2
    rw [hz', neg_sq] at h1
    unfold siz
    calc y * D ≤ y * (A * (1 + (Δ / y) ^ 2) ^ A * ‖deriv (fwdMapInv W t) (y * Complex.I - (Δ : ℂ))‖) := by gcongr
      _ ≤ y * ((A + 1) * (1 + (Δ / y) ^ 2) ^ (A + 1) * ‖deriv (fwdMapInv W t) (y * Complex.I - (Δ : ℂ))‖) := by
          gcongr; linarith
      _ = _ := by ring
  · have h1 := (hdist _ hd hi y hy (-(Δ / y))).2.1
    rw [hz', neg_sq] at h1
    unfold siz
    calc _ ≤ (A * (1 + (Δ / y) ^ 2) ^ A * D) * y := by gcongr
      _ ≤ ((A + 1) * (1 + (Δ / y) ^ 2) ^ (A + 1) * D) * y := by gcongr; linarith
      _ = _ := by ring

/-- **The step in time.** -/
theorem time_step : ∃ A : ℝ, 1 ≤ A ∧ ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 → ∀ s t y : ℝ, 0 ≤ s → 0 ≤ t → 0 < y →
    |s - t| ≤ y ^ 2 → ‖tip W s y - tip W t y‖ ≤ A * (1 + ((W s - W t) / y) ^ 2) ^ A * siz W t y := by
  obtain ⟨A₁, hA₁, hstep⟩ := kd_time_step
  obtain ⟨A₂, hA₂, hhor⟩ := horizontal
  have hAA : 1 ≤ A₁ ^ 2 * A₂ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA₁) (one_le_pow₀ hA₂)
  have q1 : A₁ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [one_le_pow₀ hA₂ (n := 2), sq_nonneg A₁]
  have q2 : A₂ ^ 2 * A₁ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [sq_nonneg A₂]
  have q3 : A₂ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [one_le_pow₀ hA₁ (n := 2), sq_nonneg A₂]
  have q4 : A₁ ^ 2 * A₂ ≤ A₁ ^ 2 * A₂ ^ 2 := by nlinarith [sq_nonneg A₁]
  refine ⟨2 * (A₁ ^ 2 * A₂ ^ 2) + 2 * A₂, by linarith, fun W hW hW0 s t y hs ht hy hst => ?_⟩
  set A := 2 * (A₁ ^ 2 * A₂ ^ 2) + 2 * A₂ with hA
  have him : ((y : ℂ) * Complex.I).im = y := by simp
  set X := 1 + ((W s - W t) / y) ^ 2 with hXd
  have hX : (1 : ℝ) ≤ X := by nlinarith [sq_nonneg ((W s - W t) / y)]
  have hX0 : 0 < X := by linarith
  have hx1 : (1 : ℝ) ≤ X ^ A := Real.one_le_rpow hX (by linarith)
  have hx2 : X ^ A₂ ≤ X ^ A := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hx3 : X ^ A₂ * X ^ A₂ ≤ X ^ A := by
    rw [← Real.rpow_add hX0]; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hb := siz_nonneg W t hy
  rcases le_total t s with h | h
  · -- the step forward from `t`
    obtain ⟨h', rfl⟩ : ∃ h' : ℝ, s = t + h' := ⟨s - t, by ring⟩
    have hh : 0 ≤ h' := by linarith
    rw [add_sub_cancel_left, abs_of_nonneg hh] at hst
    obtain ⟨e1, -, e3⟩ := hstep W hW hW0 t h' ht hh (y * Complex.I) (by rwa [him]) (by rwa [him])
    rw [him] at e3
    obtain ⟨e4, e5, -⟩ := hhor W hW hW0 (t + h') y (W (t + h') - W t) hs hy
    have e6 : siz W (t + h') y ≤ A₂ * X ^ A₂ * (A₁ * siz W t y) := by
      refine e5.trans ?_
      have : y * ‖deriv (fwdMapInv W (t + h')) (y * Complex.I - ((W (t + h') - W t : ℝ) : ℂ))‖ ≤ A₁ * siz W t y := by
        unfold siz; nlinarith [mul_le_mul_of_nonneg_left e1 hy.le]
      gcongr
    calc ‖tip W (t + h') y - tip W t y‖
        ≤ ‖tip W (t + h') y - fwdMapInv W (t + h') (y * Complex.I - ((W (t + h') - W t : ℝ) : ℂ))‖ +
          ‖fwdMapInv W (t + h') (y * Complex.I - ((W (t + h') - W t : ℝ) : ℂ)) - tip W t y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A₂ * X ^ A₂ * (A₂ * X ^ A₂ * (A₁ * siz W t y)) + A₁ * y * ‖deriv (fwdMapInv W t) (y * Complex.I)‖ :=
          add_le_add (e4.trans (by gcongr)) e3
      _ = A₂ ^ 2 * A₁ * (X ^ A₂ * X ^ A₂) * siz W t y + A₁ * 1 * siz W t y := by unfold siz; ring
      _ ≤ (A₁ ^ 2 * A₂ ^ 2) * X ^ A * siz W t y + (A₁ ^ 2 * A₂ ^ 2) * X ^ A * siz W t y := by gcongr
      _ = (2 * (A₁ ^ 2 * A₂ ^ 2)) * X ^ A * siz W t y := by ring
      _ ≤ A * X ^ A * siz W t y := by gcongr; linarith
  · -- the step forward from `s`
    obtain ⟨h', rfl⟩ : ∃ h' : ℝ, t = s + h' := ⟨t - s, by ring⟩
    have hh : 0 ≤ h' := by linarith
    rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg hh] at hst
    obtain ⟨-, e2, e3⟩ := hstep W hW hW0 s h' hs hh (y * Complex.I) (by rwa [him]) (by rwa [him])
    rw [him] at e3
    obtain ⟨e4, -, e6⟩ := hhor W hW hW0 (s + h') y (W (s + h') - W s) ht hy
    have hXe : 1 + ((W (s + h') - W s) / y) ^ 2 = X := by rw [hXd]; ring
    rw [hXe] at e4 e6
    calc ‖tip W s y - tip W (s + h') y‖
        ≤ ‖tip W s y - fwdMapInv W (s + h') (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ))‖ +
          ‖fwdMapInv W (s + h') (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ)) - tip W (s + h') y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A₁ * y * (A₁ * ‖deriv (fwdMapInv W (s + h')) (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ))‖) + A₂ * X ^ A₂ * siz W (s + h') y := by
          refine add_le_add ?_ ?_
          · rw [norm_sub_rev]; exact e3.trans (by gcongr)
          · rw [norm_sub_rev]; exact e4
      _ = A₁ ^ 2 * (‖deriv (fwdMapInv W (s + h')) (y * Complex.I - ((W (s + h') - W s : ℝ) : ℂ))‖ * y) + A₂ * X ^ A₂ * siz W (s + h') y := by ring
      _ ≤ A₁ ^ 2 * (A₂ * X ^ A₂ * siz W (s + h') y) + A₂ * X ^ A₂ * siz W (s + h') y := by gcongr
      _ = A₁ ^ 2 * A₂ * X ^ A₂ * siz W (s + h') y + A₂ * X ^ A₂ * siz W (s + h') y := by ring
      _ ≤ (A₁ ^ 2 * A₂ ^ 2) * X ^ A * siz W (s + h') y + (A₁ ^ 2 * A₂ ^ 2) * X ^ A * siz W (s + h') y := by gcongr
      _ = (2 * (A₁ ^ 2 * A₂ ^ 2)) * X ^ A * siz W (s + h') y := by ring
      _ ≤ A * X ^ A * siz W (s + h') y := by gcongr; linarith

/-- **The step in height.** -/
theorem height_step : ∃ A : ℝ, 1 ≤ A ∧ ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 → ∀ t y : ℝ, 0 ≤ t → 0 < y →
    ‖tip W t (y / 2) - tip W t y‖ ≤ A * siz W t y ∧ siz W t y ≤ A * siz W t (y / 2) := by
  obtain ⟨A, hA, hdist⟩ := kd_distortion
  refine ⟨2 * A, by linarith, fun W hW hW0 t y ht hy => ?_⟩
  have hd := differentiableOn_fwdMapInv hW hW0 ht
  have hi := injOn_fwdMapInv hW hW0 ht
  constructor
  · set S : Set ℂ := segment ℝ (((y / 2 : ℝ) : ℂ) * Complex.I) (y * Complex.I)
    have hSm : ∀ z ∈ S, ∃ s ∈ Icc (1 / 2 : ℝ) 2, z = ((s * y : ℝ) : ℂ) * Complex.I := by
      rintro z ⟨p, q, hp, hq, hpq, rfl⟩
      refine ⟨p / 2 + q, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [Complex.real_smul]
      push_cast; ring
    have hder : ∀ z ∈ S, ‖deriv (fwdMapInv W t) z‖ ≤ A * ‖deriv (fwdMapInv W t) (y * Complex.I)‖ := by
      intro z hz
      obtain ⟨s, hs, rfl⟩ := hSm z hz
      exact ((hdist _ hd hi y hy 0).1 s hs).1
    have hmv := (convex_segment (((y / 2 : ℝ) : ℂ) * Complex.I) (y * Complex.I)).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := fwdMapInv W t) (fun z hz => by
        obtain ⟨s, hs, rfl⟩ := hSm z hz
        refine differentiableAt_fwdMapInv hW hW0 ht (show 0 < (((s * y : ℝ) : ℂ) * Complex.I).im from ?_)
        have : 0 < s * y := mul_pos (by linarith [hs.1]) hy
        simpa using this)
      hder (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    refine hmv.trans ?_
    have h1 : ‖((y / 2 : ℝ) : ℂ) * Complex.I - (y : ℂ) * Complex.I‖ = y / 2 := by
      rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show y / 2 - y = -(y / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h1]
    unfold siz
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ A) (norm_nonneg (deriv (fwdMapInv W t) (y * Complex.I)))) hy.le
    nlinarith
  · have h1 := ((hdist _ hd hi (y / 2) (by positivity) 0).1 2 ⟨by norm_num, le_rfl⟩).1
    rw [show 2 * (y / 2) = y by ring] at h1
    unfold siz
    calc _ ≤ y * (A * ‖deriv (fwdMapInv W t) (((y / 2 : ℝ) : ℂ) * Complex.I)‖) := by gcongr
      _ = _ := by ring

end CriticalFK.P302
