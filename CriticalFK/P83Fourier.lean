import CriticalFK.P83Bridge
import CriticalFK.P83Char
import CriticalFK.P83Calculus

/-! U3.fourier: decay of the characteristic function of the critical disk volume. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P83
open CriticalFK.S03

/-- The stopped bound for `diskChar`, given a set of contracting perimeters. -/
lemma char_stopped (hfin : ∀ p : ℕ, 0 < diskPartition p X ∧ diskPartition p X ≠ ⊤)
    (h33 : E3_3) (θ : ℝ) (S : Finset ℕ) {b β s x : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hκ : 0 ≤ 1-b*β) (hS : ∀ i ∈ S, ‖diskChar i θ‖ ≤ 1-b)
    (hβ : ∀ m : ℕ, s ≤ m → β ≤ ∑ i ∈ S, peelProbability m (.bridge i))
    (T p : ℕ) (hx : 0 ≤ x) (hh : hittingMass s T p ≤ ENNReal.ofReal x) :
    ‖diskChar p θ‖ ≤ x + (1-b*β)^T := by
  have h := stopped_bound hfin h33 (z := X * Complex.exp (Complex.I * θ)) (norm_point θ).le
    (fun p => ‖diskChar p θ‖) (fun p => norm_diskChar_eq hfin p θ) hs hκ (fun m hm => by
      have hm1 : 1 ≤ m := by
        have : (0:ℝ) < m := hs.trans_le hm
        exact_mod_cast this
      obtain ⟨h1, h2⟩ := case_factor_sum hfin h33 hm1 (fun p => ‖diskChar p θ‖)
        (fun i => norm_nonneg _) (fun i => norm_diskChar_le_one hfin i θ) S hS
      refine ⟨h1, h2.trans ?_⟩
      have := mul_le_mul_of_nonneg_left (hβ m hm) hb
      linarith) T p
  have h' := h.trans (add_le_add_left hh _)
  rw [← ENNReal.ofReal_add hx (pow_nonneg hκ T)] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hx (pow_nonneg hκ T))).mp h'

theorem U3_fourier_of (h32 : S03.E3_2) (h33 : S03.E3_3) (hcd : S03.U3_criticalDisk)
    (h37 : S03.E3_7) (him : S03.U3_inverseMoment) : S03.U3_fourier := by
  intro a ha
  have hfin : ∀ p : ℕ, 0 < diskPartition p X ∧ diskPartition p X ≠ ⊤ :=
    fun p => ⟨(hcd.1 p).1, (hcd.1 p).2.1⟩
  obtain ⟨Cₐ, Pₐ, hCₐ, -, -, hhit⟩ := him a ha
  obtain ⟨c₁, hc₁, hc₁1, hwin⟩ := window_mass hcd
  obtain ⟨b, hb, hb1, I, -, hlarge⟩ := char_large h37
  set q₀ : ℝ := max 3 (max I Pₐ) with hq₀
  have hq3 : 3 ≤ q₀ := le_max_left _ _
  have hqI : (I:ℝ) ≤ q₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hqP : (Pₐ:ℝ) ≤ q₀ := (le_max_right _ _).trans (le_max_right _ _)
  set δ : ℝ := Real.log q₀^2/q₀^2 with hδ
  have hl₀ := one_le_log hq3
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    have := Real.log_le_self (show 0 ≤ q₀ by linarith)
    gcongr
  obtain ⟨b₂, hb₂, hb₂1, htwo⟩ := char_two hfin h32 hδ0
  obtain ⟨r, hr, hbr⟩ := bridge_lower hcd
  set β₂ := min (r * f 2) 1
  have hβ₂ : 0 < β₂ := lt_min (mul_pos hr (hcd.1 2).2.2) one_pos
  have hβ₂1 : β₂ ≤ 1 := min_le_right _ _
  obtain ⟨D₁, hD₁, hdec₁⟩ := decay a (b*c₁/2) (by positivity)
  obtain ⟨D₂, hD₂, hdec₂⟩ := decay a (b₂*β₂/2) (by positivity)
  -- the explicit stopped bound
  have main : ∀ (p : ℕ) (q : ℝ), q₀ ≤ q → 100*q ≤ p →
      0 ≤ 1-c₁*b*Real.log q/q ∧
      ‖diskChar p (Real.log q^2/q^2)‖ ≤ Cₐ*(q/p)^(a/2) +
        (1-c₁*b*Real.log q/q)^⌊√(p*q)/Real.log √(p*q)⌋₊ := by
    intro p q hq hpq
    have hq3' := hq3.trans hq
    have hq0 : 0 < q := by linarith
    have hp0 : (0:ℝ) < p := by linarith
    have l1 := one_le_log hq3'
    have hκ : 0 ≤ 1-b*(c₁*Real.log q/q) := by
      have h1 : Real.log q/q ≤ 1 := (div_le_one hq0).mpr (Real.log_le_self hq0.le)
      have h0 : 0 ≤ Real.log q/q := by positivity
      have h2 : c₁*(Real.log q/q) ≤ 1 := mul_le_one₀ hc₁1 h0 h1
      have h3 : b*(c₁*(Real.log q/q)) ≤ 1 := mul_le_one₀ hb1.le (by positivity) h2
      rw [mul_div_assoc]; linarith
    have hs10 : 10*q ≤ √(p*q) := by
      apply Real.le_sqrt_of_sq_le; nlinarith
    have hsp : √(p*q) ≤ p := by
      rw [Real.sqrt_le_left hp0.le]; nlinarith
    have hs1 : 1 < √(p*q) := by linarith
    have hh := hhit p ⌊√(p*q)/Real.log √(p*q)⌋₊ √(p*q) (by linarith) hsp
      (Nat.floor_le (by linarith [one_le_div_log hs1]))
    have e : c₁*b*Real.log q/q = b*(c₁*Real.log q/q) := by ring
    have e2 : (√(p*q)/p)^a = (q/p)^(a/2) := by
      have : √(p*q)/p = √(q/p) := by
        have h : (p:ℝ)*q = p^2*(q/p) := by field_simp
        rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
        field_simp
      rw [this, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [e2] at hh
    rw [e]
    refine ⟨hκ, char_stopped hfin h33 _ (window q) (by linarith : 0 < √(p*q)) hb.le hκ ?_ ?_ _ p
      (by positivity) hh⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := (mem_window hq0.le).mp hi
      obtain ⟨h3, h4⟩ := window_freq hq3' h1 h2
      have : I ≤ i := by
        have : (I:ℝ) ≤ i := by linarith
        exact_mod_cast this
      exact hlarge i this _ h3 h4
    · intro m hm
      exact hwin q m hq3' (hs10.trans hm)
  -- frequencies bounded away from zero
  have fixed : ∀ p : ℕ, max 900 (Pₐ^2) ≤ p → ∀ θ : ℝ, δ ≤ θ → θ ≤ Real.pi/2 →
      ‖diskChar p θ‖ ≤ (Cₐ+D₂)*(p:ℝ)^(-(a/2)) := by
    intro p hp θ h1 h2
    have hp9 : (900:ℝ) ≤ p := by exact_mod_cast (le_max_left _ _).trans hp
    have hpP : (Pₐ:ℝ)^2 ≤ p := by exact_mod_cast (le_max_right _ _).trans hp
    have hp0 : (0:ℝ) < p := by linarith
    have hs30 : 30 ≤ √(p:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hsP : (Pₐ:ℝ) ≤ √(p:ℝ) := Real.le_sqrt_of_sq_le hpP
    have hsq := Real.sq_sqrt hp0.le
    have hsp : √(p:ℝ) ≤ p := by nlinarith
    have hκ : 0 ≤ 1-b₂*β₂ := by nlinarith
    have hx1 := one_le_div_log (show 1 < √(p:ℝ) by linarith)
    have hh := hhit p ⌊√(p:ℝ)/Real.log √p⌋₊ √p hsP hsp (Nat.floor_le (by linarith))
    have e2 : (√(p:ℝ)/p)^a = (p:ℝ)^(-(a/2)) := by
      have : √(p:ℝ)/p = (p:ℝ)^(-(1/2:ℝ)) := by
        rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, Real.sqrt_div_self']; simp
      rw [this, ← Real.rpow_mul hp0.le]; congr 1; ring
    rw [e2] at hh
    have hmain := char_stopped hfin h33 θ {2} (b := b₂) (β := β₂) (by linarith : 0 < √(p:ℝ))
      hb₂.le hκ (by simpa using htwo θ h1 h2) (fun m hm => by
        have : 30 ≤ m := by
          have : (30:ℝ) ≤ m := hs30.trans hm
          exact_mod_cast this
        rw [Finset.sum_singleton]
        exact (min_le_left _ _).trans (hbr m 2 this (by omega))) _ p (by positivity) hh
    have hpow := one_sub_pow_le (y := b₂*β₂) (by linarith) ⌊√(p:ℝ)/Real.log √p⌋₊
    have hl : 0 < Real.log p := Real.log_pos (by linarith)
    have hd := hdec₂ p (b₂*β₂*⌊√(p:ℝ)/Real.log √p⌋₊) (by linarith) (by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (floor_half hx1) (by positivity))
      rw [Real.log_sqrt hp0.le]
      calc b₂*β₂/2*√(p:ℝ)/(1+Real.log p/2) ≤ b₂*β₂/2*√(p:ℝ)/(Real.log p/2) := by
            gcongr; linarith
        _ = _ := by ring)
    linarith
  set C := Cₐ+D₁+2^(a/4)*(Cₐ+D₂)
  have hA : 0 < (2:ℝ)^(a/4)*(Cₐ+D₂) := by positivity
  refine ⟨C, 10000, δ, q₀, c₁, b, max 900 (Pₐ^2), by positivity, by norm_num, hδ0, ?_, ?_, hc₁,
    hb, hb1, (by norm_num : 2 ≤ 900).trans (le_max_left _ _), ?_, ?_⟩
  · linarith [Real.pi_gt_three]
  · linarith [Real.exp_one_lt_three]
  · intro p hp θ' h1 h2
    rw [← norm_diskChar_abs]
    set θ := |θ'|
    have hp9 : 900 ≤ p := (le_max_left _ _).trans hp
    have hp9' : (900:ℝ) ≤ p := by exact_mod_cast hp9
    have hp0 : (0:ℝ) < p := by linarith
    have lp : 1 ≤ Real.log p := one_le_log (by linarith)
    have hv : 0 < v p := by unfold v; positivity
    have hθ : 0 < θ := lt_of_lt_of_le (by positivity) h1
    rcases le_total θ δ with hd | hd
    · obtain ⟨q, hq, hqθ⟩ := exists_scale hq3 hθ hd
      have hq3' := hq3.trans hq
      have hq0 : 0 < q := by linarith
      have lq := one_le_log hq3'
      have hpq : 100*q ≤ p := scale_small hq3' (by omega) (by rw [hqθ]; exact h1)
      obtain ⟨hκ, hm⟩ := main p q hq hpq
      have hc := step_count hq3' hpq (b := b*c₁) (by positivity)
      have e : c₁*b*Real.log q/q = b*c₁*Real.log q/q := by ring
      have hd := hdec₁ (p/q) _ (by rw [le_div_iff₀ hq0]; linarith) hc
      have hpow := one_sub_pow_le (y := c₁*b*Real.log q/q) (by linarith)
        ⌊√(p*q)/Real.log √(p*q)⌋₊
      rw [← e] at hd
      have e3 : ((p:ℝ)/q)^(-(a/2)) = (q/p)^(a/2) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rw [e3] at hd
      rw [hqθ] at hm
      have hcmp : (q/p)^(a/2) ≤ (v p/θ)^(a/4) := by
        have h3 : (q/p)^2 ≤ v p/θ := by
          have l3 : Real.log q ≤ Real.log p := Real.log_le_log hq0 (by linarith)
          rw [← hqθ, le_div_iff₀ (by positivity)]
          unfold v
          calc (q/p)^2*(Real.log q^2/q^2) = Real.log q^2/(p:ℝ)^2 := by field_simp
            _ ≤ _ := by gcongr
        calc (q/p)^(a/2) = ((q/p)^2)^(a/4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by positivity)
      calc ‖diskChar p θ‖ ≤ (Cₐ+D₁)*(q/p)^(a/2) := by linarith
        _ ≤ (Cₐ+D₁)*(v p/θ)^(a/4) := by gcongr
        _ ≤ C*(v p/θ)^(a/4) := by gcongr; linarith
    · have hf := fixed p hp θ hd h2
      have hcmp : (p:ℝ)^(-(a/2)) ≤ 2^(a/4)*(v p/θ)^(a/4) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        calc (p:ℝ)^(-(a/2)) = (((p:ℝ)^2)⁻¹)^(a/4) := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
                ← Real.rpow_neg hp0.le]
              congr 1; push_cast; ring
          _ ≤ _ := by
              apply Real.rpow_le_rpow (by positivity) _ (by positivity)
              have hθ2 : θ ≤ 2 := h2.trans (by linarith [Real.pi_le_four])
              rw [mul_div_assoc', le_div_iff₀ hθ]
              unfold v
              rw [inv_mul_eq_div, mul_div_assoc']
              gcongr
              nlinarith
      calc ‖diskChar p θ‖ ≤ (Cₐ+D₂)*(p:ℝ)^(-(a/2)) := hf
        _ ≤ (Cₐ+D₂)*(2^(a/4)*(v p/θ)^(a/4)) := by gcongr
        _ = (2^(a/4)*(Cₐ+D₂))*(v p/θ)^(a/4) := by ring
        _ ≤ C*(v p/θ)^(a/4) := by gcongr; linarith
  · intro p q hp hq _ _ h10
    have hq0 : 0 < q := by linarith
    have hpq : 100*q ≤ p := by
      have h1 : (10*q)^2 ≤ p*q := by
        rw [← Real.sq_sqrt (show 0 ≤ (p:ℝ)*q by positivity)]; gcongr
      nlinarith
    obtain ⟨hκ, hm⟩ := main p q hq hpq
    refine ⟨hκ, hm.trans ?_⟩
    gcongr
    linarith

end CriticalFK.P83
