import CriticalFK.P393Words

/-! Short blocks: for a small duration the local limit theorem beats the
probability to leave the box. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P393
open CriticalFK.P33

variable {w : ℤ → ℝ}

lemma cauchy_lower {a t x : ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ 4 * a) (hx : |x| ≤ a) :
    1 / (64 * a) ≤ F05.cauchyDensity (Real.pi * t / 2) x := by
  have hp := Real.pi_pos
  have hp2 := Real.two_le_pi
  have hp4 := Real.pi_le_four
  have ht : 0 < t := ha.trans_le h1
  set s := Real.pi * t / 2 with hs
  have hts : t ≤ s := by rw [hs]; nlinarith
  have hs0 : 0 < s := ht.trans_le hts
  have hx2 : x ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hs8 : s ≤ 8 * a := by rw [hs]; nlinarith
  unfold F05.cauchyDensity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : Real.pi * (s ^ 2 + x ^ 2) ≤ 4 * (2 * s ^ 2) := by gcongr; linarith
  nlinarith [mul_le_mul_of_nonneg_left hs8 hs0.le]

lemma pair_lower {a t : ℝ} {x : ℝ × ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ 4 * a)
    (hx : ‖x‖ ≤ a) : 1 / (4096 * a ^ 2) ≤ S12.cauchyPairDensity t x := by
  have h := norm_prod_le_iff.1 hx
  calc _ = 1 / (64 * a) * (1 / (64 * a)) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul (cauchy_lower ha h1 h2 h.1) (cauchy_lower ha h1 h2 h.2)
      (by positivity) (F05.cauchyDensity_pos _ _ (by have := Real.pi_pos; nlinarith)).le

lemma scaled_eq (P : ℝ) (z : S12.IntegerEndpoint) : S12.scaledEndpoint P z = P⁻¹ • realEnd z := by
  unfold S12.scaledEndpoint realEnd; ext <;> simp [div_eq_inv_mul]

lemma norm_scaled_le {P a : ℝ} (hP : 0 < P) {z : S12.IntegerEndpoint} (hz : ‖realEnd z‖ ≤ a * P) :
    ‖S12.scaledEndpoint P z‖ ≤ a := by
  rw [scaled_eq, norm_smul, norm_inv, Real.norm_of_nonneg hP.le, inv_mul_le_iff₀ hP]
  linarith

/-- One block of a short duration stays in the box of radius `κ P` with the
full order of the local limit theorem. -/
theorem short_block (h : LogTail w) {κ : ℝ} (hκ : 0 < κ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
      ∀ n : ℕ, duration P n ∈ Icc a (4 * a) → ∀ z : S12.IntegerEndpoint,
        ‖realEnd z‖ ≤ a * P →
        ENNReal.ofReal (1 / (16384 * a ^ 2) / P ^ 2) ≤ wordLaw w n (stay n (κ * P) z) := by
  obtain ⟨δ, P₁, hδ, W⟩ := walk_short_oscillation h (ε := κ / 3) (η := 1 / 1000000)
    (by positivity) (by norm_num)
  refine ⟨min (κ / 3) (δ / 4), by positivity, fun a ha hle => ?_⟩
  have hκa : a ≤ κ / 3 := hle.trans (min_le_left _ _)
  have hδa : 4 * a ≤ δ := by linarith [hle.trans (min_le_right (κ / 3) (δ / 4))]
  obtain ⟨P₂, L⟩ := joint_local_limit h (a := a / 3) (A := 4 * a) (by positivity) (by linarith)
    (ε := 1 / (8192 * a ^ 2)) (by positivity)
  obtain ⟨P₃, T⟩ := eventually_atTop.1
    (tendsto_peelingTime.eventually (eventually_ge_atTop (6 / a)))
  refine ⟨max P₁ (max P₂ P₃), fun P hP h1 n hn z hz => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hP
  obtain ⟨p1, p2, p3⟩ := hP
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos h1
  have hTa : 1 / F05.peelingTime P ≤ a / 6 := by
    rw [div_le_iff₀ hT]
    have := T P p3
    rw [div_le_iff₀ ha] at this; linarith
  -- the mass with prescribed displacement
  have good : 1 / (8192 * a ^ 2) / P ^ 2 ≤ endMass w n z := by
    have e1 := (abs_lt.1 (L P p2 h1 n ⟨by linarith [hn.1], hn.2⟩ z)).1
    have e2 := pair_lower ha hn.1 hn.2 (norm_scaled_le hP0 hz)
    have e3 : 1 / (4096 * a ^ 2) = 2 * (1 / (8192 * a ^ 2)) := by field_simp; norm_num
    rw [div_le_iff₀ (by positivity)]; linarith
  -- the two halves
  have half : ∀ m : ℕ, duration P m ∈ Icc (a / 3) (4 * a) → ∀ y,
      wordLaw w m {v | S12.integerEndpoint v = y} ≤ ENNReal.ofReal (10 / a ^ 2 / P ^ 2) := by
    intro m hm y
    rw [← ofReal_endMass h]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 := (abs_lt.1 (L P p2 h1 m hm y)).2
    have e2 := pairDensity_le (by positivity : 0 < a / 3) hm.1 (S12.scaledEndpoint P y)
    have e3 : 1 / (a / 3) ^ 2 = 9 / a ^ 2 := by field_simp; norm_num
    have e4 : 1 / (8192 * a ^ 2) ≤ 1 / a ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith [sq_nonneg a]
    have e5 : 10 / a ^ 2 = 9 / a ^ 2 + 1 / a ^ 2 := by ring
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨m, r, hmr, hm1, hm2, hr1, hr2⟩ : ∃ m r : ℕ, n = m + r ∧
      (n : ℝ) ≤ 2 * m + 1 ∧ m ≤ n ∧ (n : ℝ) ≤ 2 * r + 1 ∧ r ≤ n := by
    refine ⟨n / 2, n - n / 2, by omega, ?_, by omega, ?_, by omega⟩
    · have : n ≤ 2 * (n / 2) + 1 := by omega
      exact_mod_cast this
    · have : n ≤ 2 * (n - n / 2) + 1 := by omega
      exact_mod_cast this
  have dur : ∀ m : ℕ, (n : ℝ) ≤ 2 * m + 1 → m ≤ n → duration P m ∈ Icc (a / 3) (4 * a) := by
    intro m h2 h3
    have e1 : duration P n ≤ 2 * duration P m + 1 / F05.peelingTime P := by
      unfold duration
      calc (n : ℝ) / F05.peelingTime P ≤ (2 * m + 1) / F05.peelingTime P := by gcongr
        _ = _ := by ring
    have e2 : duration P m ≤ duration P n := by
      unfold duration; gcongr
    exact ⟨by linarith [hn.1], e2.trans hn.2⟩
  subst hmr
  have dm := dur m hm1 hm2
  have dr := dur r hr1 hr2
  have hzK : ‖realEnd z‖ ≤ κ * P / 3 := hz.trans (by nlinarith)
  have ek : κ * P / 3 = κ / 3 * P := by ring
  have bad := leave_bridge_le h hzK (half m dm) (half r dr)
  have small : ∀ k : ℕ, duration P k ∈ Icc (a / 3) (4 * a) →
      wordLaw w k (leave k (κ * P / 3)) ≤ ENNReal.ofReal (1 / 1000000) := by
    intro k hk
    rw [ek]; exact (W P p1 h1 k (hk.2.trans hδa)).le
  have bad' : wordLaw w (m + r) ({v | S12.integerEndpoint v = z} ∩ leave (m + r) (κ * P)) ≤
      ENNReal.ofReal (1 / (16384 * a ^ 2) / P ^ 2) := by
    refine bad.trans ((add_le_add (mul_le_mul_left (small m dm) _)
      (mul_le_mul_left (small r dr) _)).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 1 / a ^ 2 / P ^ 2 := by positivity
    calc _ = (1 / 50000) * (1 / a ^ 2 / P ^ 2) := by ring
      _ ≤ (1 / 16384) * (1 / a ^ 2 / P ^ 2) := by gcongr; norm_num
      _ = _ := by field_simp
  have cover : {v : Fin (m + r) → S08.RawMove | S12.integerEndpoint v = z} ⊆
      stay (m + r) (κ * P) z ∪ ({v | S12.integerEndpoint v = z} ∩ leave (m + r) (κ * P)) := by
    intro v hv
    by_cases hl : v ∈ leave (m + r) (κ * P)
    · exact Or.inr ⟨hv, hl⟩
    · exact Or.inl ⟨hv, fun j hj => by by_contra hc; exact hl ⟨j, hj, not_le.1 hc⟩⟩
  have tot := (measure_mono cover).trans (measure_union_le (μ := wordLaw w (m + r)) _ _)
  rw [← ofReal_endMass h] at tot
  have g2 : ENNReal.ofReal (1 / (16384 * a ^ 2) / P ^ 2) + ENNReal.ofReal (1 / (16384 * a ^ 2) / P ^ 2)
      ≤ ENNReal.ofReal (endMass w (m + r) z) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) good)
    field_simp; norm_num
  have g3 := g2.trans (tot.trans (add_le_add le_rfl bad'))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 g3

end CriticalFK.P393
