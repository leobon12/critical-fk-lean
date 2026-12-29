import CriticalFK.P201Chain

/-! P201: two points with images at distance `r`: there is a ball of definite hyperbolic size such that
from every point `z` of it, the two points look near and far, or the image of the neighbourhood of `z`
is large. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.ExtMillerWu (kK one_le_kK half_dist)
open scoped ENNReal
namespace CriticalFK.P201
open CriticalFK.P25

/-- The constant. -/
def kap (θ : ℝ) : ℝ := 2 * kK * (12 / θ + kK) + 1

theorem kap_pos {θ : ℝ} (h : 0 < θ) : 0 < kap θ := by
  have := one_le_kK; unfold kap; positivity

/-- The distance at which a point is far. -/
def farR (F : ℂ → ℂ) (θ r : ℝ) (z : ℂ) : ℝ := z.im * (r / (kap θ * sz F z)) ^ (1 / θ)

/-- `z` sees the two points near and far. -/
def Sees (F : ℂ → ℂ) (θ r : ℝ) (w w' z : ℂ) : Prop := r < kap θ * sz F z ∨
  ((dist w z.re < 4 * z.im ∨ dist w' z.re < 4 * z.im) ∧
    (farR F θ r z < dist w z.re ∨ farR F θ r z < dist w' z.re))

variable {F : ℂ → ℂ}

/-- The ball lies above one of the two points, at a height which is comparable to the distance of the two
points, or at the height of the point. -/
theorem big_cell_above (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hn : ∀ z ∈ H, deriv F z ≠ 0) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) {r : ℝ} (hr : 0 < r) {w w' : ℂ} (hw : w ∈ H) (hw' : w' ∈ H)
    (hF : r ≤ ‖F w - F w'‖) : ∃ z₀ ∈ H, (∃ v : ℂ, (v = w ∨ v = w') ∧ z₀.re = v.re ∧ v.im ≤ z₀.im ∧
      z₀.im ≤ max (2 * dist w w') v.im) ∧ ∀ z ∈ closedBall z₀ (z₀.im / 2), Sees F θ r w w' z := by
  by_contra hcon
  push Not at hcon
  have hk := one_le_kK
  have hκ := kap_pos h0
  set κ := kap θ with hκd
  set A := 2 * kK * (r / κ) with hA
  have hA0 : 0 < A := by positivity
  set s := dist w w' with hs
  have hne : w ≠ w' := fun e => by rw [e, sub_self, norm_zero] at hF; linarith
  have hs0 : 0 < s := dist_pos.2 hne
  have hw0 : 0 < w.im := hw
  have hw0' : 0 < w'.im := hw'
  -- the size along the vertical lines above the two points
  have key : ∀ v : ℂ, (v = w ∨ v = w') → ∀ y, v.im ≤ y → y ≤ max (2 * s) v.im → sz F (v.re + y * Complex.I) ≤ A ∧
      sz F (v.re + y * Complex.I) ≤ A * (3 * y / s) ^ θ := by
    intro v hv y hy hyM
    have hv0 : 0 < v.im := by rcases hv with rfl | rfl <;> assumption
    have hy0 : 0 < y := hv0.trans_le hy
    set z₀ : ℂ := v.re + y * Complex.I with hz₀
    have him : z₀.im = y := vert_im _ _
    have hre : z₀.re = v.re := vert_re _ _
    obtain ⟨z, hz, hns⟩ := hcon z₀ (vert_mem _ hy0) ⟨v, hv, hre, him ▸ hy, him ▸ hyM⟩
    obtain ⟨hzH, a1, a2, a3, -⟩ := sz_le hd hi (vert_mem _ hy0) (mem_closedBall.1 hz)
    rw [him] at a1 a2
    unfold Sees at hns
    push Not at hns
    obtain ⟨b1, b2⟩ := hns
    have hz0 : 0 < z.im := hzH
    have hnear : dist v z.re < 4 * z.im := by
      have c1 : dist v (v.re : ℂ) = v.im := by
        rw [dist_eq_norm, show v - (v.re : ℂ) = v.im * Complex.I by
          apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hv0]
      have c2 : dist (v.re : ℂ) (z.re : ℂ) ≤ y / 2 := by
        have := (Complex.abs_re_le_norm (z - z₀)).trans (le_of_eq_of_le (dist_eq_norm z z₀).symm (mem_closedBall.1 hz))
        rw [Complex.sub_re, hre, him] at this
        rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact this
      linarith [dist_triangle v (v.re : ℂ) (z.re : ℂ)]
    have hfar := b2 (by rcases hv with rfl | rfl; exacts [Or.inl hnear, Or.inr hnear])
    have hsz : 0 < sz F z := mul_pos hz0 (norm_pos_iff.2 (hn z hzH))
    have e1 : sz F z ≤ r / κ := by rw [le_div_iff₀ hκ, mul_comm]; exact b1
    have e2 : s ≤ 2 * farR F θ r z := by
      have := dist_triangle_right w w' (z.re : ℂ)
      linarith [hfar.1, hfar.2]
    have e3 : sz F z ≤ r / κ * (2 * z.im / s) ^ θ := by
      have f1 : s / (2 * z.im) ≤ (r / (κ * sz F z)) ^ (1 / θ) := by
        rw [div_le_iff₀ (by positivity)]
        unfold farR at e2; linarith
      have f2 := Real.rpow_le_rpow (by positivity) f1 h0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h0.ne', Real.rpow_one] at f2
      have f3 : (2 * z.im / s) ^ θ = ((s / (2 * z.im)) ^ θ)⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [f3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc sz F z * (s / (2 * z.im)) ^ θ ≤ sz F z * (r / (κ * sz F z)) := by gcongr
        _ = r / κ := by field_simp
    refine ⟨a3.trans ?_, a3.trans ?_⟩
    · rw [hA]; gcongr
    · have e4 : sz F z ≤ r / κ * (3 * y / s) ^ θ := by
        refine e3.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ h0.le)
          (by positivity))
        exact div_le_div_of_nonneg_right (by linarith) hs0.le
      calc 2 * kK * sz F z ≤ 2 * kK * (r / κ * (3 * y / s) ^ θ) := by gcongr
        _ = _ := by rw [hA]; ring
  have eta : ∀ v : ℂ, (v.re + v.im * Complex.I : ℂ) = v := Complex.re_add_im
  have hκr : A * (12 / θ + kK) < r := by
    rw [hA, show 2 * kK * (r / κ) * (12 / θ + kK) = r * (2 * kK * (12 / θ + kK)) / κ by ring, div_lt_iff₀ hκ]
    refine mul_lt_mul_of_pos_left ?_ hr
    rw [hκd]; unfold kap; linarith
  have hAk : kK * A < r := lt_of_le_of_lt (by have : 0 < 12 / θ := by positivity
                                              nlinarith) hκr
  by_cases c0 : 2 * s ≤ w.im
  · have k1 := (key w (Or.inl rfl) w.im le_rfl (le_max_right _ _)).1
    rw [eta] at k1
    have k2 := (sz_le hd hi hw (w := w') (by rw [dist_comm]; linarith)).2.2.2.2
    rw [norm_sub_rev] at k2
    have : kK * sz F w ≤ kK * A := by gcongr
    linarith
  by_cases c1 : 2 * s ≤ w'.im
  · have k1 := (key w' (Or.inr rfl) w'.im le_rfl (le_max_right _ _)).1
    rw [eta] at k1
    have k2 := (sz_le hd hi hw' (w := w) (show dist w w' ≤ _ by linarith)).2.2.2.2
    have : kK * sz F w' ≤ kK * A := by gcongr
    linarith
  push Not at c0 c1
  have vert : ∀ v : ℂ, (v = w ∨ v = w') → v.im ≤ 2 * s → 0 < v.im →
      ‖F (v.re + (2 * s : ℝ) * Complex.I) - F v‖ ≤ 6 * A / θ := by
    intro v hv hv1 hv0
    have := chain hd v.re (y₀ := v.im) (s := 2 * s) (M := 6 * A) (θ := θ) hv0 hv1 h0 (by positivity)
      fun y hy => by
        refine ((key v hv y hy.1 (hy.2.trans (le_max_left _ _))).2).trans ?_
        have hy0 : 0 < y := hv0.trans_le hy.1
        rw [show 3 * y / s = 6 * (y / (2 * s)) by field_simp; norm_num, Real.mul_rpow (by norm_num) (by positivity)]
        have h6 : (6 : ℝ) ^ θ ≤ 6 := by
          calc (6 : ℝ) ^ θ ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
            _ = 6 := Real.rpow_one 6
        calc A * (6 ^ θ * (y / (2 * s)) ^ θ) = 6 ^ θ * (A * (y / (2 * s)) ^ θ) := by ring
          _ ≤ 6 * (A * (y / (2 * s)) ^ θ) := by gcongr
          _ = _ := by ring
    rwa [eta] at this
  have v1 := vert w (Or.inl rfl) c0.le hw0
  have v2 := vert w' (Or.inr rfl) c1.le hw0'
  have hor : ‖F (w'.re + (2 * s : ℝ) * Complex.I) - F (w.re + (2 * s : ℝ) * Complex.I)‖ ≤ kK * A := by
    have hm : (w.re + (2 * s : ℝ) * Complex.I : ℂ) ∈ H := vert_mem _ (by positivity)
    have h2 := (sz_le hd hi hm (w := (w'.re + (2 * s : ℝ) * Complex.I : ℂ)) (by
      rw [vert_im, dist_eq_norm, add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have := Complex.abs_re_le_norm (w' - w)
      rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at this
      linarith)).2.2.2.2
    refine h2.trans ?_
    gcongr
    exact (key w (Or.inl rfl) _ c0.le (le_max_left _ _)).1
  have tot : ‖F w - F w'‖ ≤ 6 * A / θ + kK * A + 6 * A / θ := by
    set a := F w; set b := F w'
    set a' := F (w.re + (2 * s : ℝ) * Complex.I); set b' := F (w'.re + (2 * s : ℝ) * Complex.I)
    have e : a - b = -(a' - a) - (b' - a') + (b' - b) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hor)) v2)
    rw [norm_neg]; exact v1
  have : 6 * A / θ + kK * A + 6 * A / θ = A * (12 / θ + kK) := by ring
  linarith

theorem big_cell (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) (hn : ∀ z ∈ H, deriv F z ≠ 0) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) {r : ℝ} (hr : 0 < r) {w w' : ℂ} (hw : w ∈ H) (hw' : w' ∈ H)
    (hF : r ≤ ‖F w - F w'‖) : ∃ z₀ ∈ H, ∀ z ∈ closedBall z₀ (z₀.im / 2), Sees F θ r w w' z := by
  obtain ⟨z₀, h2, -, h3⟩ := big_cell_above hd hi hn h0 h1 hr hw hw' hF
  exact ⟨z₀, h2, h3⟩

end CriticalFK.P201
