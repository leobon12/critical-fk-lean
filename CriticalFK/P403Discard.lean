import CriticalFK.S21StatementsErasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! P403: allocation discard (p. 200) and the weighted erasure tail (E11.6),
the latter by Chernoff from `S21.ErasureMoment`. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open Filter
namespace CriticalFK.P403
open CriticalFK.S21

theorem U11_2_AllocationDiscard_of : CriticalFK.S21.U11_2_AllocationDiscard := by
  intro p N r mass η c α B C hη hc hα hB hC hp hN h A hA
  have hβ : 0 < η * α := mul_pos hη hα
  set Q : ℝ := B * C ^ 2 + A * C with hQ
  have hQ0 : 0 < Q := by positivity
  have hL : Tendsto (fun n => Real.log (p n)) atTop atTop := Real.tendsto_log_atTop.comp hp
  have h2 : ∀ᶠ x : ℝ in atTop, x ^ 2 ≤ c / Q * Real.exp (η * α * x) := by
    have := (isLittleO_pow_exp_pos_mul_atTop 2 hβ).def (div_pos hc hQ0)
    filter_upwards [this] with x hx
    simpa [abs_of_pos (Real.exp_pos _)] using hx
  filter_upwards [h, hL.eventually h2, hL.eventually_ge_atTop 1, hp.eventually_gt_atTop 0,
    hN.eventually_ge_atTop 0] with n hn hx hL1 hp0 hN0
  obtain ⟨hr, hNC, hm⟩ := hn
  refine hm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  set L := Real.log (p n)
  have hrα : Real.exp (η * α * L) ≤ r n ^ α := by
    calc Real.exp (η * α * L) = (p n ^ η) ^ α := by
          rw [← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]; congr 1; ring
      _ ≤ r n ^ α := Real.rpow_le_rpow (by positivity) hr hα.le
  have h3 : Q * L ^ 2 ≤ c * Real.exp (η * α * L) := by
    have := mul_le_mul_of_nonneg_left hx hQ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hQ0.ne'] at this
  have h4 : N n ^ 2 ≤ C ^ 2 * L ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hN0 hNC 2
  have h5 : A * N n ≤ A * C * L ^ 2 := by
    have : C * L ≤ C * L ^ 2 := by nlinarith
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h4 hB
  have h7 := mul_le_mul_of_nonneg_left hrα hc.le
  rw [hQ] at h3
  nlinarith

lemma forced_mono {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ)
    {F G : (Fin n → Fin 2 × ℤ) → ℝ≥0∞} (h : ∀ w, F w ≤ G w) :
    forcedIntegral I z F ≤ forcedIntegral I z G :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (h _) _

lemma forced_const_mul {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ)
    (k : ℝ≥0∞) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    forcedIntegral I z (fun w => k * F w) = k * forcedIntegral I z F := by
  unfold forcedIntegral
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by ring

/-- One bin is at most linear in the range with an arbitrarily small slope. -/
lemma bin_le {G Λ : ℝ} (hG : 0 ≤ G) (hΛ : 1 ≤ Λ) :
    (erasureBin G : ℝ) ≤ G / Λ + (Real.log Λ + 1) := by
  have h0 : 0 < Λ := by linarith
  have h1 : (erasureBin G : ℝ) < Real.log (1 + G) + 1 :=
    Nat.ceil_lt_add_one (Real.log_nonneg (by linarith))
  have h2 : Real.log (1 + G) = Real.log ((1 + G) / Λ) + Real.log Λ := by
    rw [Real.log_div (by linarith) h0.ne']; ring
  have h3 := Real.log_le_sub_one_of_pos (show 0 < (1 + G) / Λ by positivity)
  have h4 : 1 / Λ ≤ 1 := by rw [div_le_one h0]; exact hΛ
  have h5 := add_div 1 G Λ
  linarith

lemma r_pos_of {s : Scales} (hR : 2 ≤ s.R) {j : ℕ} (h : 0 < s.r j) : 0 < s.T := by
  have : (0 : ℝ) < (s.R : ℝ) ^ j := by positivity
  unfold Scales.r at h
  exact (div_pos_iff_of_pos_right this).1 h

lemma r_anti {s : Scales} (hR : 2 ≤ s.R) (hT : 0 < s.T) {i j : ℕ} (h : i ≤ j) :
    s.r j ≤ s.r i := by
  unfold Scales.r
  have : (1 : ℝ) ≤ s.R := by exact_mod_cast (by omega : 1 ≤ s.R)
  gcongr

lemma P_pos {s : Scales} {j : ℕ} (h : 1 < s.r j) : 0 < s.P j := by
  have := Real.log_pos h
  unfold Scales.P
  positivity

theorem ErasureDiscard_of (h1 : CriticalFK.S21.ErasureMoment) :
    CriticalFK.S21.ErasureDiscard := by
  intro D R M ε A B hD hR hM hε hA hB
  obtain ⟨t, C, t₀, ht, hC, ht₀, hmom⟩ := h1 D R M hD hR hM
  set Λ : ℝ := max 1 (2 * (A + B + C) / (t * ε)) with hΛd
  have hΛ : 1 ≤ Λ := le_max_left _ _
  have hΛ0 : 0 < Λ := by linarith
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have hpay : A + B + C ≤ t * (Λ * ε / 2) := by
    have : 2 * (A + B + C) / (t * ε) ≤ Λ := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  refine ⟨min 1 (ε / (2 * (Real.log Λ + 1))), t₀, by positivity, ht₀, ?_⟩
  intro m n q H s U E I z weight hH hm hsR hr hT hE hw
  have hH0 : 0 < H := by linarith
  have hmH : (m : ℝ) ≤ H := hm.trans (by
    simpa using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) _) hH0.le)
  have hmε : (m : ℝ) * (Real.log Λ + 1) ≤ ε / 2 * H := by
    have h := hm.trans (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) _) hH0.le)
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ Real.log Λ + 1 by linarith)
    refine h'.trans (le_of_eq ?_)
    field_simp
  have hT0 : 0 < s.T := r_pos_of (hsR ▸ hR) (by linarith : 0 < s.r (s.J + 1))
  have hone : ∀ a, forcedIntegral (I a) (z a) (fun w =>
      if ε * H < ((E a).totalBins s w : ℝ) then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (-(A + B) * H)) := by
    intro a
    obtain ⟨hg, hI, hdep⟩ := hE a
    set S : (Fin n → Fin 2 × ℤ) → ℝ := fun w =>
      ∑ e, erasureSize (wordPath w) ((E a).first e) ((E a).last e) (s.P ((E a).depth e)) with hS
    have hpt : ∀ w, (if ε * H < ((E a).totalBins s w : ℝ) then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (Real.exp (-(t * (Λ * ε / 2) * H))) *
          ENNReal.ofReal (Real.exp (t * S w)) := by
      intro w
      split_ifs with hbad
      · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        have hb : ((E a).totalBins s w : ℝ) ≤ S w / Λ + m * (Real.log Λ + 1) := by
          rw [hS]
          unfold ErasureLayout.totalBins
          push_cast
          rw [Finset.sum_div]
          refine (Finset.sum_le_sum fun e _ => bin_le (Λ := Λ) ?_ hΛ).trans (le_of_eq ?_)
          · have : 1 < s.r ((E a).depth e) := lt_of_lt_of_le (lt_of_lt_of_le ht₀ hr)
              (r_anti (hsR ▸ hR) hT0 (by have := (hg e).1; omega))
            have := P_pos this
            unfold erasureSize erasedRange
            positivity
          · rw [Finset.sum_add_distrib]; simp; ring
        have hS1 : ε / 2 * H ≤ S w / Λ := by linarith
        rw [le_div_iff₀ hΛ0] at hS1
        have := mul_le_mul_of_nonneg_left hS1 ht.le
        linarith
      · exact zero_le
    refine (forced_mono _ _ hpt).trans ?_
    rw [forced_const_mul]
    have hM' := hmom m n s U (E a) (I a) (z a) hsR hr hT hg hdep hI
    refine (mul_le_mul_right hM' _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have e1 := mul_le_mul_of_nonneg_right hpay hH0.le
    have e2 := mul_le_mul_of_nonneg_left hmH hC.le
    linarith
  calc (∑ a, weight a * forcedIntegral (I a) (z a) (fun w =>
        if ε * H < ((E a).totalBins s w : ℝ) then 1 else 0))
      ≤ ∑ a, weight a * ENNReal.ofReal (Real.exp (-(A + B) * H)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_right (hone a) _
    _ = (∑ a, weight a) * ENNReal.ofReal (Real.exp (-(A + B) * H)) := by
        rw [Finset.sum_mul]
    _ ≤ ENNReal.ofReal (Real.exp (B * H)) * ENNReal.ofReal (Real.exp (-(A + B) * H)) :=
        mul_le_mul_left hw _
    _ = ENNReal.ofReal (Real.exp (-A * H)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

end CriticalFK.P403
