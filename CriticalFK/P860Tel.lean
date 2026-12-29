import CriticalFK.P860Step
import CriticalFK.P302VarKey

/-!
# P860: a long piece of the image of the curve contains a time at which the inverse map is large

`φ t` is the limit of `G(f̂_t(iy))` as `y → 0`. If a time interval `J` has two points with `|φ x₁ - φ x₂| ≥ D`, then there are a
mesh time `k 4^{-m} ∈ J` and a time `s ∈ J` near it with `y |(G ∘ f̂_s)'(iy)| ≥ β D y^{1/128}`, `y = 2^{1-m}`, and `G(f̂_s(iy))` is
within `D` of `φ s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology QuantumZipper QuantumZipper.RS CriticalFK.P302

namespace CriticalFK.P860

/-- The time step for a driver which is Hölder of every exponent below `1/2`. -/
theorem time_step_holderG {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G H) (hGi : InjOn G H) {W : ℝ → ℝ} (hW : Continuous W)
    (hW0 : W 0 = 0) {N : ℕ} (hol : Hol W N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N, ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → |s - t| ≤ y ^ 2 →
      ‖tipG G W s y - tipG G W t y‖ ≤ L * y ^ (-(1 / 256) : ℝ) * sizG G W t y := by
  obtain ⟨A, hA, hstep⟩ := time_stepG
  have hA0 : 0 < A := by linarith
  have hq : 0 < 1 / (1024 * A) := by positivity
  have hq1 : 1 / (1024 * A) ≤ 1 / 1024 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  obtain ⟨Ch, hCh, hC⟩ := hol (1 / 2 - 1 / (1024 * A)) (by linarith)
  refine ⟨A * (1 + Ch ^ 2) ^ A, by positivity, fun s hs t ht y hy hy1 hst => ?_⟩
  have h1 : |W s - W t| ≤ Ch * y ^ (2 * (1 / 2 - 1 / (1024 * A))) := by
    refine (hC s hs t ht (hst.trans (by nlinarith))).trans ?_
    rw [Real.rpow_mul hy.le, Real.rpow_two]
    have h12 : 0 ≤ 1 / 2 - 1 / (1024 * A) := by linarith
    gcongr
  have h2 := horiz_factor_le hy (by linarith) (by linarith : 1 / 2 - 1 / (1024 * A) ≤ 1 / 2) hA0.le h1
  have h3 : (4 * (1 / 2 - 1 / (1024 * A)) - 2) * A = -(1 / 256) := by field_simp; ring
  rw [h3] at h2
  refine (hstep G hGd hGi W hW hW0 s t y hs.1 ht.1 hy hst).trans ?_
  have := sizG_nonneg G W t hy
  calc _ ≤ A * ((1 + Ch ^ 2) ^ A * y ^ (-(1 / 256) : ℝ)) * sizG G W t y := by gcongr
    _ = _ := by ring

/-- **A long piece contains a large value.** -/
theorem exists_largeG {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G H) (hGi : InjOn G H) {W : ℝ → ℝ} (hW : Continuous W)
    (hW0 : W 0 = 0) {N : ℕ} (hol : Hol W N) :
    ∃ β > (0 : ℝ), ∀ (φ : ℝ → ℂ) (J : Set ℝ), J.OrdConnected → J ⊆ Icc 0 N →
      (∀ t ∈ J, Tendsto (fun m => tipG G W t (ym m)) atTop (𝓝 (φ t))) → ∀ m₀ : ℕ, 2 ≤ m₀ →
      (∀ k ∈ Finset.range (N * 4 ^ m₀ + 1), (k : ℝ) * (1 / 4 : ℝ) ^ m₀ ∉ J) → ∀ D > (0 : ℝ), ∀ x₁ ∈ J, ∀ x₂ ∈ J,
        D ≤ dist (φ x₁) (φ x₂) →
          ∃ m ≥ m₀, ∃ k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J ∧ ∃ s ∈ J, |(k : ℝ) * (1 / 4 : ℝ) ^ m - s| ≤ (1 / 4 : ℝ) ^ m ∧
            β * D * ym m ^ (1 / 128 : ℝ) ≤ sizG G W s (ym m) ∧ dist (tipG G W s (ym m)) (φ s) ≤ D := by
  classical
  obtain ⟨L, hL, hT⟩ := time_step_holderG hGd hGi hW hW0 hol
  obtain ⟨A, hA, hH⟩ := height_stepG
  set q : ℝ := (1 / 2 : ℝ) ^ (1 / 128 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  set c : ℝ := A ^ 2 / (1 - q) with hc
  have hc0 : 0 < c := by have : 0 < 1 - q := by linarith
                         positivity
  have hcq : c * q + A ^ 2 * q ≤ c := by
    have h1 : c * (1 - q) = A ^ 2 := by rw [hc]; field_simp [(by linarith : (1 : ℝ) - q ≠ 0)]
    nlinarith [sq_nonneg A]
  refine ⟨1 / (8 * (c + L + 1)), by positivity, fun φ J hJ hJN hlim m₀ hm₀ hno D hD x₁ hx₁ x₂ hx₂ hx => ?_⟩
  set η := 1 / (8 * (c + L + 1)) * D with hη
  have hη0 : 0 < η := by positivity
  have hηD : η * (c + L + 1) = D / 8 := by rw [hη]; field_simp
  have hηc : η * c ≤ D / 8 := by rw [← hηD]; gcongr; linarith
  have hηL : η * L ≤ D / 8 := by rw [← hηD]; gcongr; linarith
  by_contra hcon
  push Not at hcon
  have hNh : ∀ m : ℕ, (N : ℝ) ≤ ((N * 4 ^ m : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m := fun m => by
    push_cast
    rw [mul_assoc, ← mul_pow]; norm_num
  have hne : x₁ ≠ x₂ := fun h => by rw [h, dist_self] at hx; linarith
  -- the first level with a mesh point in `J`
  have hex : ∃ m, m₀ ≤ m ∧ ∃ k ∈ Finset.range (N * 4 ^ m + 1), (k : ℝ) * (1 / 4 : ℝ) ^ m ∈ J := by
    have h0 : 0 < |x₁ - x₂| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (1 / 4 : ℝ) < 1)
    refine ⟨max m₀ n, le_max_left _ _, ?_⟩
    by_contra h
    push Not at h
    have h1 := short_of_grid hJ (by positivity) hJN (hNh _) h hx₁ hx₂
    have h2 : (1 / 4 : ℝ) ^ (max m₀ n) ≤ (1 / 4) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    linarith
  set j := Nat.find hex with hj
  obtain ⟨hj₀, κ, -, hτ⟩ := Nat.find_spec hex
  have hjlt : m₀ < j := by
    refine lt_of_le_of_ne hj₀ fun h => ?_
    obtain ⟨-, k, hk, hkJ⟩ := Nat.find_spec hex
    rw [← hj, ← h] at hk hkJ
    exact hno k hk hkJ
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hshort : |x₁ - x₂| ≤ ym j ^ 2 := by
    have h1 : ∀ k ∈ Finset.range (N * 4 ^ i + 1), (k : ℝ) * (1 / 4 : ℝ) ^ i ∉ J := fun k hk hkJ =>
      Nat.find_min hex (show i < Nat.find hex by omega) ⟨by omega, k, hk, hkJ⟩
    have h2 := short_of_grid hJ (by positivity) hJN (hNh i) h1 hx₁ hx₂
    rw [ym_sq, hi, pow_succ]; linarith
  have hyle : ∀ m, j ≤ m → ym m ≤ 1 / 2 := fun m hm => ym_le (by omega)
  -- the hypothesis of the contradiction, without mesh times
  have hsz : ∀ m, j ≤ m → ∀ s ∈ J, dist (tipG G W s (ym m)) (φ s) ≤ D → sizG G W s (ym m) ≤ η * ym m ^ (1 / 128 : ℝ) := by
    intro m hm s hs hd
    obtain ⟨k, hk1, hk2⟩ := grid_near hJ hτ hs (hJN hs).1 hm
    by_contra hlt
    push Not at hlt
    exact absurd hd (not_le.2 (hcon m (by omega) k hk1 s hs hk2 hlt.le))
  have hyq : ∀ m, ym (m + 1) ^ (1 / 128 : ℝ) = q * ym m ^ (1 / 128 : ℝ) := fun m => by
    rw [ym_succ, show ym m / 2 = 1 / 2 * ym m by ring, Real.mul_rpow (by norm_num) (ym_pos m).le]
  have hy1 : ∀ m, j ≤ m → ym m ^ (1 / 128 : ℝ) ≤ 1 := fun m hm =>
    Real.rpow_le_one (ym_pos m).le (by linarith [hyle m hm]) (by norm_num)
  have key : ∀ t ∈ J, dist (tipG G W t (ym j)) (φ t) ≤ D / 4 := by
    intro t ht
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hlim t ht) (D / 8) (by positivity)
    have h1 : ∀ n m, j ≤ m → M ≤ m + n → dist (tipG G W t (ym m)) (φ t) ≤ D / 8 + η * c * ym m ^ (1 / 128 : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro m _ hMm
        have : 0 ≤ η * c * ym m ^ (1 / 128 : ℝ) := by have := ym_pos m; positivity
        linarith [hM m hMm]
      | succ n ih =>
        intro m hm hMm
        have h2 := ih (m + 1) (by omega) (by omega)
        have hy0 := ym_pos m
        have hyp : 0 < ym m ^ (1 / 128 : ℝ) := by positivity
        have h3 := hsz (m + 1) (by omega) t ht (by
          have h5 := hy1 (m + 1) (by omega)
          have h6 : η * c * ym (m + 1) ^ (1 / 128 : ℝ) ≤ η * c * 1 := by gcongr
          linarith)
        obtain ⟨b1, b2⟩ := hH G hGd hGi W hW hW0 t (ym m) (hJN ht).1 hy0
        rw [← ym_succ] at b1 b2
        have h4 : ‖tipG G W t (ym (m + 1)) - tipG G W t (ym m)‖ ≤ A ^ 2 * η * (q * ym m ^ (1 / 128 : ℝ)) := by
          refine b1.trans ?_
          calc _ ≤ A * (A * (η * ym (m + 1) ^ (1 / 128 : ℝ))) :=
                mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))) (by linarith)
            _ = _ := by rw [hyq]; ring
        rw [hyq] at h2
        have h5 := dist_triangle_left (tipG G W t (ym m)) (φ t) (tipG G W t (ym (m + 1)))
        rw [← dist_eq_norm] at h4
        have h6 : η * ym m ^ (1 / 128 : ℝ) * (c * q + A ^ 2 * q) ≤ η * ym m ^ (1 / 128 : ℝ) * c := by gcongr
        linarith
    have h2 := h1 M j le_rfl (by omega)
    have h3 : η * c * ym j ^ (1 / 128 : ℝ) ≤ η * c * 1 := by gcongr; exact hy1 j le_rfl
    linarith
  have h1 := key x₁ hx₁
  have h2 := key x₂ hx₂
  have h3 : ‖tipG G W x₁ (ym j) - tipG G W x₂ (ym j)‖ ≤ D / 8 := by
    have h0 := ym_pos j
    refine (hT x₁ (hJN hx₁) x₂ (hJN hx₂) (ym j) h0 (hyle j le_rfl) hshort).trans ?_
    have h4 := hsz j le_rfl x₂ hx₂ (h2.trans (by linarith))
    calc L * ym j ^ (-(1 / 256) : ℝ) * sizG G W x₂ (ym j)
        ≤ L * ym j ^ (-(1 / 256) : ℝ) * (η * ym j ^ (1 / 128 : ℝ)) := by gcongr
      _ = η * L * (ym j ^ (-(1 / 256) : ℝ) * ym j ^ (1 / 128 : ℝ)) := by ring
      _ = η * L * ym j ^ (1 / 256 : ℝ) := by rw [← Real.rpow_add h0]; norm_num
      _ ≤ η * L * 1 := by
          gcongr; exact Real.rpow_le_one h0.le (by linarith [hyle j le_rfl]) (by norm_num)
      _ ≤ D / 8 := by linarith
  rw [← dist_eq_norm] at h3
  have h5 := dist_triangle4 (φ x₁) (tipG G W x₁ (ym j)) (tipG G W x₂ (ym j)) (φ x₂)
  rw [dist_comm (φ x₁) (tipG _ _ _ _)] at h5
  linarith

end CriticalFK.P860
