import CriticalFK.P201LenArea

/-! P201: a point whose image is far from the image of a boundary ray: there is a ball of definite
hyperbolic size such that from every point `z` of it, the point is near while the end of the ray is far,
or the image of the neighbourhood of `z` is large. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.ExtMillerWu (kK one_le_kK half_dist)
open scoped ENNReal
namespace CriticalFK.P201
open CriticalFK.P25

/-- The constant. -/
def kq (θ : ℝ) : ℝ := 4 * kK * (3 / θ + 5 * kK) + 1

theorem kq_pos {θ : ℝ} (h : 0 < θ) : 0 < kq θ := by
  have := one_le_kK; unfold kq; positivity

/-- `z` has a large size, or it is near to the set `W` and has a large size relative to the distance from `0`. -/
def Bz (F : ℂ → ℂ) (θ r : ℝ) (W : Set ℂ) (z : ℂ) : Prop :=
  r < kq θ * sz F z ∨ ((∃ w ∈ W, dist w z.re < 4 * z.im) ∧ r < kq θ * sz F z * (|z.re| / z.im) ^ θ)

variable {F : ℂ → ℂ}

/-- A horizontal step. -/
theorem hor_step (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) {A Y : ℝ} (hY : 0 < Y)
    (hs : ∀ z ∈ H, sz F z ≤ A) {x x' : ℝ} (h : |x' - x| ≤ Y / 2) :
    ‖F (x' + Y * Complex.I) - F (x + Y * Complex.I)‖ ≤ kK * A := by
  have hm := vert_mem x hY
  have h2 := (sz_le hd hi hm (w := (x' + Y * Complex.I : ℂ)) (by
    rw [vert_im, dist_eq_norm, add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]; exact h)).2.2.2.2
  exact h2.trans (mul_le_mul_of_nonneg_left (hs _ hm) (by linarith [one_le_kK]))

theorem far_det (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hn : ∀ z ∈ H, deriv F z ≠ 0) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) {r : ℝ} (hr : 0 < r) (hA : volume (F '' H) ≤ ENNReal.ofReal ((r / 8) ^ 2))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hc : ∀ u : ℝ, 0 < s * u → ContinuousWithinAt F (insert (u : ℂ) H) u)
    {W : Set ℂ} {w : ℂ} (hw : w ∈ H) (hwW : w ∈ W) (hF : ∀ u : ℝ, 0 < s * u → r ≤ ‖F w - F u‖) :
    ∃ z₀ ∈ H, ∀ z ∈ closedBall z₀ (z₀.im / 2), Bz F θ r W z := by
  by_contra hcon
  push Not at hcon
  have hk := one_le_kK
  have hκ := kq_pos h0
  set κ := kq θ with hκd
  set A := 2 * kK * (r / κ) with hAd
  have hA0 : 0 < A := by positivity
  have hw0 : 0 < w.im := hw
  set v := w.re with hv
  -- the sizes
  have key : ∀ z₀ ∈ H, sz F z₀ ≤ A := fun z₀ hz₀ => by
    obtain ⟨z, hz, hns⟩ := hcon z₀ hz₀
    obtain ⟨hzH, -, -, a3, -⟩ := sz_le hd hi hz₀ (mem_closedBall.1 hz)
    unfold Bz at hns
    push Not at hns
    refine a3.trans ?_
    rw [hAd]
    have : sz F z ≤ r / κ := by rw [le_div_iff₀ hκ, mul_comm]; exact hns.1
    gcongr
  have key2 : ∀ y, w.im ≤ y → y ≤ |v| → sz F (v + y * Complex.I) ≤ 3 * A * (y / |v|) ^ θ := by
    intro y hy hyv
    have hy0 : 0 < y := hw0.trans_le hy
    have hv0 : 0 < |v| := hy0.trans_le hyv
    set z₀ : ℂ := v + y * Complex.I with hz₀
    have him : z₀.im = y := vert_im _ _
    have hre : z₀.re = v := vert_re _ _
    obtain ⟨z, hz, hns⟩ := hcon z₀ (vert_mem _ hy0)
    obtain ⟨hzH, a1, a2, a3, -⟩ := sz_le hd hi (vert_mem _ hy0) (mem_closedBall.1 hz)
    rw [him] at a1 a2
    unfold Bz at hns
    push Not at hns
    have hz0 : 0 < z.im := hzH
    have c0 : |z.re - v| ≤ y / 2 := by
      have := (Complex.abs_re_le_norm (z - z₀)).trans (le_of_eq_of_le (dist_eq_norm z z₀).symm (mem_closedBall.1 hz))
      rwa [Complex.sub_re, hre, him] at this
    have hnear : dist w z.re < 4 * z.im := by
      have c1 : dist w (v : ℂ) = w.im := by
        rw [dist_eq_norm, show w - (v : ℂ) = w.im * Complex.I by
          apply Complex.ext <;> simp [hv], norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hw0]
      have c2 : dist (v : ℂ) (z.re : ℂ) ≤ y / 2 := by
        rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact c0
      linarith [dist_triangle w (v : ℂ) (z.re : ℂ)]
    have b2 := hns.2 ⟨w, hwW, hnear⟩
    have hsz : 0 < sz F z := mul_pos hz0 (norm_pos_iff.2 (hn z hzH))
    have c3 : |v| / 2 ≤ |z.re| := by
      have := abs_sub_abs_le_abs_sub v z.re
      rw [abs_sub_comm] at this
      linarith
    have c4 : |v| / (3 * y) ≤ |z.re| / z.im := by
      rw [div_le_div_iff₀ (by positivity) hz0]
      nlinarith
    have e3 : sz F z ≤ r / κ * (3 * y / |v|) ^ θ := by
      have f2 : (|v| / (3 * y)) ^ θ ≤ (|z.re| / z.im) ^ θ := Real.rpow_le_rpow (by positivity) c4 h0.le
      have f3 : (3 * y / |v|) ^ θ = ((|v| / (3 * y)) ^ θ)⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      have f4 : 0 < (|v| / (3 * y)) ^ θ := by positivity
      rw [f3, ← div_eq_mul_inv, le_div_iff₀ f4, le_div_iff₀ hκ]
      calc sz F z * (|v| / (3 * y)) ^ θ * κ = κ * sz F z * (|v| / (3 * y)) ^ θ := by ring
        _ ≤ κ * sz F z * (|z.re| / z.im) ^ θ := by gcongr
        _ ≤ r := b2
    refine a3.trans ?_
    have h3 : (3 : ℝ) ^ θ ≤ 3 := by
      calc (3 : ℝ) ^ θ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 3 := Real.rpow_one 3
    calc 2 * kK * sz F z ≤ 2 * kK * (r / κ * (3 * y / |v|) ^ θ) := by gcongr
      _ = A * ((3 : ℝ) ^ θ * (y / |v|) ^ θ) := by
        rw [hAd, show 3 * y / |v| = 3 * (y / |v|) by ring, Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ A * (3 * (y / |v|) ^ θ) := by gcongr
      _ = _ := by ring
  set Y := max |v| w.im with hYd
  have hY : 0 < Y := hw0.trans_le (le_max_right _ _)
  have ew : (v + w.im * Complex.I : ℂ) = w := Complex.re_add_im w
  have s1 : ‖F (v + Y * Complex.I) - F w‖ ≤ 3 * A / θ := by
    rcases le_total w.im |v| with h2 | h2
    · rw [hYd, max_eq_left h2]
      have := chain hd v hw0 h2 h0 (by positivity : 0 ≤ 3 * A) fun y hy => key2 y hy.1 hy.2
      rwa [ew] at this
    · rw [hYd, max_eq_right h2, ew, sub_self, norm_zero]; positivity
  have hvY : |v| ≤ Y := le_max_left _ _
  -- to the point above the ray
  have hstep : ∀ x x' : ℝ, |x' - x| ≤ Y / 2 → ‖F (x' + Y * Complex.I) - F (x + Y * Complex.I)‖ ≤ kK * A :=
    fun x x' h => hor_step hd hi hY key h
  have hsY : |s * Y - v| ≤ 2 * Y := by
    refine (abs_sub _ _).trans ?_
    have : |s * Y| = Y := by rcases hs with rfl | rfl <;> simp [abs_of_pos hY]
    rw [this]; linarith
  set D := (s * Y - v) / 4 with hD
  have hDle : |D| ≤ Y / 2 := by rw [hD, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have t1 := hstep v (v + D) (by simpa using hDle)
  have t2 := hstep (v + D) (v + D + D) (by simpa using hDle)
  have t3 := hstep (v + D + D) (v + D + D + D) (by simpa using hDle)
  have t4 := hstep (v + D + D + D) (v + D + D + D + D) (by simpa using hDle)
  have eD : v + D + D + D + D = s * Y := by rw [hD]; ring
  rw [eD] at t4
  have hray : ∀ u ∈ Ioo (s * Y - Y / 2) (s * Y + Y / 2), 0 < s * u := fun u hu => by
    rcases hs with rfl | rfl
    · linarith [hu.1]
    · linarith [hu.2]
  obtain ⟨u, hu, hlen⟩ := len_area hd hi (by positivity : 0 < r / 8) hA (s * Y) hY fun u hu => hc u (hray u hu)
  have t5 := hstep (s * Y) u (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
  have hfin := hF u (hray u hu)
  have tot : ‖F w - F u‖ ≤ 3 * A / θ + 5 * (kK * A) + 2 * (r / 8) := by
    set a0 := F w; set a1 := F (v + Y * Complex.I)
    set b1 := F ((v + D : ℝ) + Y * Complex.I); set b2 := F ((v + D + D : ℝ) + Y * Complex.I)
    set b3 := F ((v + D + D + D : ℝ) + Y * Complex.I); set b4 := F ((s * Y : ℝ) + Y * Complex.I)
    set b5 := F (u + Y * Complex.I); set b6 := F u
    have e : a0 - b6 = -(a1 - a0) - (b1 - a1) - (b2 - b1) - (b3 - b2) - (b4 - b3) - (b5 - b4) + (b5 - b6) := by ring
    rw [e]
    have n := norm_add_le (-(a1 - a0) - (b1 - a1) - (b2 - b1) - (b3 - b2) - (b4 - b3) - (b5 - b4)) (b5 - b6)
    have n1 := norm_sub_le (-(a1 - a0) - (b1 - a1) - (b2 - b1) - (b3 - b2) - (b4 - b3)) (b5 - b4)
    have n2 := norm_sub_le (-(a1 - a0) - (b1 - a1) - (b2 - b1) - (b3 - b2)) (b4 - b3)
    have n3 := norm_sub_le (-(a1 - a0) - (b1 - a1) - (b2 - b1)) (b3 - b2)
    have n4 := norm_sub_le (-(a1 - a0) - (b1 - a1)) (b2 - b1)
    have n5 := norm_sub_le (-(a1 - a0)) (b1 - a1)
    rw [norm_neg] at n5
    linarith
  have e1 : 3 * A / θ + 5 * (kK * A) = r / 2 * (4 * kK * (3 / θ + 5 * kK) / κ) := by
    rw [hAd]; field_simp; norm_num
  have e2 : 4 * kK * (3 / θ + 5 * kK) / κ ≤ 1 := by
    rw [div_le_one hκ, hκd]; unfold kq; linarith
  have e3 : r / 2 * (4 * kK * (3 / θ + 5 * kK) / κ) ≤ r / 2 := by
    calc _ ≤ r / 2 * 1 := by gcongr
      _ = _ := mul_one _
  linarith

end CriticalFK.P201
