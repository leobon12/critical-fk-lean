import CriticalFK.P348Step

/-! P348: the constants of the potential exist, for every large spacing w. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open Par

theorem exp_sq {c d : ℝ} (hc : 1 ≤ c) (hd : 0 < d) : Real.exp (-d) * (c + d) ^ 2 ≤ 4 * c ^ 2 := by
  have b1 : c + d ≤ 2 * c * Real.exp (d / 2) := by
    have h1 := Real.add_one_le_exp (d / 2)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * c by linarith)
    have h3 : d * 1 ≤ d * c := mul_le_mul_of_nonneg_left hc hd.le
    linarith
  have b2 : (c + d) ^ 2 ≤ (2 * c * Real.exp (d / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) b1 2
  have h1 : Real.exp (-d) * Real.exp (d / 2) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; convert Real.exp_zero using 2; push_cast; ring
  calc _ ≤ Real.exp (-d) * (2 * c * Real.exp (d / 2)) ^ 2 := mul_le_mul_of_nonneg_left b2 (Real.exp_pos _).le
    _ = 4 * c ^ 2 * (Real.exp (-d) * Real.exp (d / 2) ^ 2) := by ring
    _ = _ := by rw [h1, mul_one]

theorem exp_lin {c w : ℝ} (hc : 1 ≤ c) (hw : 0 < w) : Real.exp (-w) * (c + w) ≤ c := by
  have b1 : Real.exp (-w) * (w + 1) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; exact Real.add_one_le_exp w
  have h1 : w * 1 ≤ w * c := mul_le_mul_of_nonneg_left hc hw.le
  calc Real.exp (-w) * (c + w) ≤ Real.exp (-w) * (c * (w + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = c * (Real.exp (-w) * (w + 1)) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left b1 (by linarith)
    _ = c := mul_one c

theorem rest_goal {c w d C1 T : ℝ} (hc : 1 ≤ c) (hw0 : 0 < w) (hC10 : 0 < C1) (_hT : 0 < T) (hd : 0 < d)
    (hwT : 512 * c ^ 3 * C1 ≤ w * T) :
    Real.exp (-d) * (Real.exp (-w) ^ 3 * C1) * (128 * (√(c + w) * ((c + d) * √(c + d)))) ≤ T := by
  have hcd : 0 < c + d := by linarith
  have hx0 := Real.exp_pos (-w)
  have hx1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hx : Real.exp (-w) ≤ 1 / w := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hw0 (by linarith [Real.add_one_le_exp w])
  have a3 : √(c + d) ≤ c + d := Real.sqrt_le_self_iff.2 (Or.inr (by linarith))
  have a4 : √(c + w) ≤ c + w := Real.sqrt_le_self_iff.2 (Or.inr (by linarith))
  have a0 : 0 ≤ Real.exp (-d) * (Real.exp (-w) ^ 3 * C1) := by positivity
  have s1 : √(c + w) * ((c + d) * √(c + d)) ≤ (c + w) * ((c + d) * (c + d)) :=
    mul_le_mul a4 (mul_le_mul_of_nonneg_left a3 hcd.le) (by positivity) (by linarith)
  have b0 : 0 ≤ 128 * C1 := by positivity
  have b1 : 128 * C1 * (Real.exp (-d) * (c + d) ^ 2) ≤ 128 * C1 * (4 * c ^ 2) := mul_le_mul_of_nonneg_left (exp_sq hc hd) b0
  have b2 : 128 * C1 * (Real.exp (-d) * (c + d) ^ 2) * (Real.exp (-w) * (c + w)) ≤ 128 * C1 * (4 * c ^ 2) * c :=
    mul_le_mul b1 (exp_lin hc hw0) (mul_nonneg hx0.le (by linarith)) (by positivity)
  have b3 : Real.exp (-w) ^ 2 ≤ Real.exp (-w) := by
    calc Real.exp (-w) ^ 2 ≤ Real.exp (-w) ^ 1 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
      _ = _ := pow_one _
  have b4 : 0 ≤ 128 * C1 * (4 * c ^ 2) * c := by positivity
  calc _ ≤ Real.exp (-d) * (Real.exp (-w) ^ 3 * C1) * (128 * ((c + w) * ((c + d) * (c + d)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (by norm_num)) a0
    _ = 128 * C1 * (Real.exp (-d) * (c + d) ^ 2) * (Real.exp (-w) * (c + w)) * Real.exp (-w) ^ 2 := by ring
    _ ≤ 128 * C1 * (4 * c ^ 2) * c * (1 / w) := mul_le_mul b2 (b3.trans hx) (sq_nonneg _) b4
    _ ≤ T := by rw [mul_one_div, div_le_iff₀ hw0]; linarith

/-- For every noise factor, charge rate and moment bound there is a spacing beyond which the potential works. The waiting time L and the
constants do not depend on the first level and on the number of levels. -/
theorem exists_good {T : ℝ≥0} (hT : 0 < T) {C0 κ : ℝ} (hC : 1 ≤ C0) (hκ : 0 < κ) (M : ℝ → ℝ) :
    ∃ w0 : ℝ, 8 ≤ w0 ∧ ∀ w : ℝ, w0 ≤ w → ∃ (L : ℕ) (c θ K k0 m : ℝ), ∀ (u0 : ℝ) (n : ℕ),
      Good ⟨w, u0, n, C0, L, κ, c, θ, K, k0, 1 / 4⟩ T m ∧ M (θ + 1) ≤ m ∧
        M (Par.Θ ⟨w, u0, n, C0, L, κ, c, θ, K, k0, 1 / 4⟩) ≤ m ∧
        M (Par.Θ ⟨w, u0, n, C0, L, κ, c, θ, K, k0, 1 / 4⟩ + θ) ≤ m := by
  have hT' : (0:ℝ) < T := hT
  obtain ⟨c, hc, hdr⟩ := sqrt_drift hT
  set Th : ℝ := (2 * κ + 16 * (9 * κ + 4)) * C0 + 1 with hTh
  set m : ℝ := max 1 (max (M (4 * Th + 1)) (max (M Th) (M (Th + 4 * Th)))) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  have hTh1 : 1 ≤ Th := by have : 0 ≤ (2 * κ + 16 * (9 * κ + 4)) * C0 := by positivity
                           linarith
  set C1 : ℝ := (4 + (4 + c) ^ 2) * m ^ 2 with hC1
  have hC10 : 0 < C1 := by positivity
  refine ⟨8 + 4 * m + 512 * c ^ 3 * C1 / T, by have : 0 ≤ 512 * c ^ 3 * C1 / T := by positivity
                                               linarith, fun w hw => ?_⟩
  have hq : 0 ≤ 512 * c ^ 3 * C1 / T := by positivity
  have hw8 : 8 ≤ w := by linarith
  have hw4 : 4 * m ≤ w := by linarith
  have hwT : 512 * c ^ 3 * C1 ≤ w * T := by
    have : 512 * c ^ 3 * C1 / T ≤ w := by linarith
    rwa [div_le_iff₀ hT'] at this
  have hw0 : 0 < w := by linarith
  set E : ℝ := Real.exp (κ * w) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set K : ℝ := Real.exp (-(2 * κ + 3) * w) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hs0 : 0 < √(c + w) := Real.sqrt_pos.2 (by linarith)
  set k0 : ℝ := 1 / (8 * √(c + w)) with hk0
  have hk00 : 0 < k0 := by positivity
  obtain ⟨L, hL⟩ := exists_nat_ge (1 + E / (k0 * (T / 16 / (E / k0) ^ 3)))
  have hL0 : 0 < E / (k0 * (T / 16 / (E / k0) ^ 3)) := by positivity
  have hLr : (0:ℝ) < L := by linarith
  -- e^{-3w} is small
  have hx : Real.exp (-w) ≤ 1 / w := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hw0 (by linarith [Real.add_one_le_exp w])
  have hx0 := Real.exp_pos (-w)
  have hx1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hKx : K ≤ Real.exp (-w) ^ 3 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; nlinarith [mul_pos hκ hw0])
  have hKE : K * E ^ 2 = Real.exp (-w) ^ 3 := by
    rw [hK, hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hx3 : Real.exp (-w) ^ 3 ≤ Real.exp (-w) := by
    calc Real.exp (-w) ^ 3 ≤ Real.exp (-w) ^ 1 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
      _ = _ := pow_one _
  refine ⟨L, c, 4 * Th, K, k0, m, fun u0 n => ⟨⟨⟨hw8, hC, by exact_mod_cast hLr, hκ, hc, by change 0 ≤ 4 * Th; linarith, ⟨hK0, ?_⟩, hk00, ?_, by norm_num, by norm_num⟩,
    rfl, rfl, rfl, hm1, ?_, hdr, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact hKx.trans (hx3.trans hx1)
  · change k0 * √(c + w) ≤ 1 / 8
    rw [hk0]; apply le_of_eq; field_simp
  · change K * m ≤ 1 / 4
    calc K * m ≤ 1 / w * m := mul_le_mul_of_nonneg_right (hKx.trans (hx3.trans hx)) hm0.le
      _ ≤ 1 / 4 := by rw [one_div_mul_eq_div, div_le_div_iff₀ hw0 (by norm_num)]; linarith
  · intro r hr hrE
    change k0 * r ≤ E at hrE
    change E / L ≤ k0 * (T / 16 / r ^ 3)
    have h1 : r ≤ E / k0 := by rw [le_div_iff₀ hk00]; linarith
    have h2 : k0 * (T / 16 / (E / k0) ^ 3) ≤ k0 * (T / 16 / r ^ 3) := by gcongr
    refine le_trans ?_ h2
    have h3 : 0 < k0 * (T / 16 / (E / k0) ^ 3) := by positivity
    rw [div_le_iff₀ hLr, ← div_le_iff₀' h3]
    linarith
  · intro d hd
    change Real.exp (-d) * K * (((1 + E) * m) ^ 2 + ((4 + c) * m) ^ 2) ≤ k0 * (T / 16 / ((c + d) * √(c + d)))
    have hcd : 0 < c + d := by linarith
    have a1 : K * (((1 + E) * m) ^ 2 + ((4 + c) * m) ^ 2) ≤ Real.exp (-w) ^ 3 * C1 := by
      have b1 : (1 + E) ^ 2 ≤ 4 * E ^ 2 := by nlinarith
      have b2 : K * ((1 + E) ^ 2 * m ^ 2) ≤ K * (4 * E ^ 2 * m ^ 2) := by gcongr
      have b3 : K * ((4 + c) ^ 2 * m ^ 2) ≤ Real.exp (-w) ^ 3 * ((4 + c) ^ 2 * m ^ 2) := by gcongr
      have b4 : K * (4 * E ^ 2 * m ^ 2) = Real.exp (-w) ^ 3 * (4 * m ^ 2) := by rw [← hKE]; ring
      rw [hC1]; nlinarith
    have goal := rest_goal hc hw0 hC10 hT' hd hwT
    have e1 : k0 * (T / 16 / ((c + d) * √(c + d))) = T / (128 * (√(c + w) * ((c + d) * √(c + d)))) := by
      rw [hk0]; field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)]
    refine le_trans ?_ goal
    have : Real.exp (-d) * K * (((1 + E) * m) ^ 2 + ((4 + c) * m) ^ 2) ≤ Real.exp (-d) * (Real.exp (-w) ^ 3 * C1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

end CriticalFK.P348
