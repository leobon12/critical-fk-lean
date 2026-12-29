import CriticalFK.S22StatementsForcing
import CriticalFK.F10TailSupremum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! P417: U11.5d from the logarithmic envelope of the raw weights (F10). -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P417

lemma power_tail {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    (Summable fun n : ℕ => (((n + N + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) ∧
    (∑' n : ℕ, (((n + N + 1 : ℕ) : ℝ) ^ (-(1 + δ)))) ≤ (N : ℝ) ^ (-δ) / δ := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + δ))) (Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hNR.trans_le hx) hxy (by linarith)
  have hi := integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + δ) < -1) hNR
  have h := hanti.tsum_comp_add_le_integral N hi
    (fun x hx => Real.rpow_nonneg (hNR.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -(1 + δ) < -1) hNR] at h
  refine ⟨?_, ?_⟩
  · have hs : Summable fun n : ℕ => ((n : ℝ) ^ (-(1 + δ))) :=
      Real.summable_nat_rpow.2 (by linarith)
    exact (summable_nat_add_iff (N + 1)).2 hs
  · refine h.trans (le_of_eq ?_)
    rw [show -(1 + δ) + 1 = -δ by ring, neg_div_neg_eq]

/-- Two-sided integer power tail beyond a real cutoff. -/
lemma integer_tail {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {B : ℝ} (hB : 1 ≤ B) :
    (∑' x : ℤ, if B < |(x : ℝ)| then ENNReal.ofReal (|(x : ℝ)| ^ (-(1 + δ))) else 0) ≤
      ENNReal.ofReal (4 / δ * B ^ (-δ)) := by
  set N := ⌊B⌋₊
  have hB0 : 0 < B := by linarith
  have hN : 0 < N := Nat.floor_pos.2 hB
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNB : B / 2 ≤ N := by
    have := Nat.lt_floor_add_one B
    change B < (N : ℝ) + 1 at this
    linarith
  let h : ℕ → ℝ≥0∞ := fun n =>
    if N < n then ENNReal.ofReal ((n : ℝ) ^ (-(1 + δ))) else 0
  have hpt : ∀ x : ℤ, (if B < |(x : ℝ)| then
      ENNReal.ofReal (|(x : ℝ)| ^ (-(1 + δ))) else 0) = h x.natAbs := fun x => by
    have he : |(x : ℝ)| = (x.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    simp only [h, he, N, Nat.floor_lt hB0.le]
  have hh : ∑' n, h n ≤ ENNReal.ofReal ((N : ℝ) ^ (-δ) / δ) := by
    obtain ⟨hs, hle⟩ := power_tail hδ hN
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := h) (k := N + 1),
      Finset.sum_eq_zero, zero_add]
    · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hle)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
      refine tsum_congr fun n => ?_
      simp only [h, ← add_assoc]
      rw [ite_eq_left (by omega)]
    · intro n hn
      have := Finset.mem_range.1 hn
      simp only [h]
      rw [ite_eq_right (by omega)]
  simp_rw [hpt]
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  have h2 : ∑' n : ℕ, h (-((n : ℤ) + 1)).natAbs ≤ ∑' n, h n := by
    have he : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
    simp_rw [he]
    exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) h
  have h1 : ∑' n : ℕ, h (n : ℤ).natAbs = ∑' n, h n := by simp
  rw [h1]
  refine (add_le_add hh (h2.trans hh)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h3 : (N : ℝ) ^ (-δ) ≤ 2 * B ^ (-δ) := by
    calc (N : ℝ) ^ (-δ) ≤ (B / 2) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hNB (by linarith)
      _ = 2 ^ δ * B ^ (-δ) := by
          rw [Real.div_rpow hB0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
      _ ≤ 2 ^ (1:ℝ) * B ^ (-δ) := by gcongr; norm_num
      _ = _ := by rw [Real.rpow_one]
  calc _ = 2 / δ * (N : ℝ) ^ (-δ) := by ring
    _ ≤ 2 / δ * (2 * B ^ (-δ)) := by gcongr
    _ = _ := by ring

/-- The logarithm is absorbed in half of the spare exponent. -/
lemma log_ratio {δ B x : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hx : B ≤ x) :
    Real.log (x + 2) ≤ (Real.log (B + 2) + 1 / δ) * (x / B) ^ δ := by
  have hB0 : 0 < B := by linarith
  have hx0 : 0 < x := by linarith
  have hr : 1 ≤ x / B := (one_le_div hB0).2 hx
  have h1 : Real.log (x + 2) ≤ Real.log (B + 2) + Real.log (x / B) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have : (B + 2) * (x / B) = x + 2 * (x / B) := by field_simp
    linarith
  have h2 := Real.log_le_rpow_div (by linarith : 0 ≤ x / B) hδ
  have h3 : 1 ≤ (x / B) ^ δ := Real.one_le_rpow hr hδ.le
  have h4 : 0 ≤ Real.log (B + 2) := Real.log_nonneg (by linarith)
  calc _ ≤ Real.log (B + 2) * 1 + (x / B) ^ δ / δ := by linarith
    _ ≤ Real.log (B + 2) * (x / B) ^ δ + (x / B) ^ δ / δ := by gcongr
    _ = _ := by ring

/-- Forced-size moment for real cutoffs `1 ≤ B`, `0 < A ≤ B`. -/
lemma moment_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) : ∃ K : ℝ, 0 < K ∧
    ∀ A B : ℝ, 0 < A → A ≤ B → 1 ≤ B →
      S22.forcedSizeMoment θ A B ≤ ENNReal.ofReal
        (K * (Real.log (B + 2) + 2 / (1 - θ)) * (A ^ (-θ) * B ^ (θ - 1))) := by
  obtain ⟨C, hC, hb⟩ := F10.rawWeight_logarithmic_envelope
  set δ := (1 - θ) / 2 with hδe
  have hδ : 0 < δ := by rw [hδe]; linarith
  refine ⟨2 * C * (4 / δ), by positivity, fun A B hA hAB hB => ?_⟩
  have hB0 : 0 < B := by linarith
  have hlB : 0 ≤ Real.log (B + 2) := Real.log_nonneg (by linarith)
  set L := Real.log (B + 2) + 1 / δ with hL
  have hL0 : 0 < L := by positivity
  have hpt : ∀ x : ℤ, (if B < |(x : ℝ)| then
      F10.rawWeight x * ENNReal.ofReal ((1 + |(x : ℝ)| / A) ^ θ) else 0) ≤
      ENNReal.ofReal (2 * C * L * A ^ (-θ) * B ^ (-δ)) *
        (if B < |(x : ℝ)| then ENNReal.ofReal (|(x : ℝ)| ^ (-(1 + δ))) else 0) := by
    intro x
    split_ifs with hx
    swap
    · simp
    set y := |(x : ℝ)|
    have hy0 : 0 < y := by linarith
    have h1 : (F10.rawWeight x).toReal ≤ C * (L * (y / B) ^ δ) / y ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine (F10.rawWeight_integer_envelope hb x).trans ?_
      gcongr
      exact log_ratio hδ hB hx.le
    have h2 : (1 + y / A) ^ θ ≤ 2 * (y ^ θ * A ^ (-θ)) := by
      have h : 1 ≤ y / A := (one_le_div hA).2 (by linarith)
      calc (1 + y / A) ^ θ ≤ (2 * (y / A)) ^ θ := by gcongr; linarith
        _ = 2 ^ θ * (y ^ θ * A ^ (-θ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow hy0.le hA.le,
              Real.rpow_neg hA.le, div_eq_mul_inv]
        _ ≤ 2 ^ (1:ℝ) * (y ^ θ * A ^ (-θ)) := by gcongr; norm_num
        _ = _ := by rw [Real.rpow_one]
    rw [← ENNReal.ofReal_toReal (F10.rawWeight_ne_top x),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ (C * (L * (y / B) ^ δ) / y ^ 2) * (2 * (y ^ θ * A ^ (-θ))) := by gcongr
      _ = 2 * C * L * A ^ (-θ) * B ^ (-δ) * (y ^ δ * y ^ θ * y ^ (-2:ℝ)) := by
          rw [Real.div_rpow hy0.le hB0.le, Real.rpow_neg hB0.le, Real.rpow_neg hy0.le 2,
            Real.rpow_two]
          field_simp
      _ = _ := by
          rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
          congr 2; rw [hδe]; ring
  unfold S22.forcedSizeMoment
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (integer_tail hδ (by rw [hδe]; linarith) hB) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal (le_of_eq _)
  have e1 : B ^ (θ - 1) = B ^ (-δ) * B ^ (-δ) := by
    rw [← Real.rpow_add hB0]; congr 1; rw [hδe]; ring
  have e2 : 2 / (1 - θ) = 1 / δ := by rw [hδe]; field_simp
  rw [e1, e2, ← hL]; ring

theorem U11_5d_of : CriticalFK.S22.U11_5d := by
  intro θ κ hθ hθ1 hκ _
  obtain ⟨K, hK, hmom⟩ := moment_le hθ hθ1
  set a : ℝ := 2 / Real.pi ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have ha2 : 1 / 8 ≤ a := by
    rw [ha, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  set M : ℝ := 2 + 2 / (1 - θ)
  have h1θ : 0 < 1 - θ := by linarith
  have hM : 0 < M := by positivity
  refine ⟨K * M / (a * κ), 1 - θ, by positivity, h1θ, Real.exp 8, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (8:ℝ)]
  intro s i₀ i₁ hR hi hr hκl
  have hR0 : (0:ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  have hR1 : (1:ℝ) ≤ s.R := by exact_mod_cast (by omega : 1 ≤ s.R)
  set r := s.r i₀ with hrdef
  set t : ℝ := (s.R : ℝ) ^ (i₀ - i₁) with ht
  have ht1 : 1 ≤ t := one_le_pow₀ hR1
  have he8 : (9:ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8:ℝ)]
  have hr9 : 9 ≤ r := he8.trans hr
  have hr0 : 0 < r := by linarith
  have hr1 : s.r i₁ = r * t := by
    simp only [hrdef, ht, S21.Scales.r]
    have : (s.R : ℝ) ^ i₀ = s.R ^ i₁ * s.R ^ (i₀ - i₁) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [hr1] at hκl
  set l := Real.log r
  set l' := Real.log (r * t)
  have hl8 : 8 ≤ l := (Real.le_log_iff_exp_le hr0).2 hr
  have hrt : r ≤ r * t := le_mul_of_one_le_right hr0.le ht1
  have hll : l ≤ l' := Real.log_le_log hr0 hrt
  have hl0 : 0 < l := by linarith
  have hl'0 : 0 < l' := by linarith
  have hP0 : s.P i₀ = a * r * l := rfl
  have hP1 : s.P i₁ = a * (r * t) * l' := by simp only [S21.Scales.P, hr1]; rfl
  have hB1 : 1 ≤ s.P i₁ := by
    rw [hP1]
    calc (1:ℝ) ≤ 1 / 8 * 9 * 8 := by norm_num
      _ ≤ _ := by
        gcongr
        · exact hr9.trans hrt
        · exact hl8.trans hll
  have hA0 : 0 < s.P i₀ := by rw [hP0]; positivity
  have hAB : s.P i₀ ≤ s.P i₁ := by rw [hP0, hP1]; gcongr
  have hlog : Real.log (s.P i₁ + 2) ≤ 2 * l' := by
    have hx : l' ≤ r * t - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have : s.P i₁ + 2 ≤ (r * t) ^ 2 := by
      have h : s.P i₁ ≤ 1 * (r * t) * (r * t - 1) := by rw [hP1]; gcongr
      nlinarith
    calc _ ≤ Real.log ((r * t) ^ 2) := Real.log_le_log (by linarith) this
      _ = _ := by rw [Real.log_pow]; norm_num [l']
  refine (hmom _ _ hA0 hAB hB1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : Real.exp (-(1 - θ) * s.g * (i₀ - i₁ : ℕ)) = t ^ (θ - 1) := by
    rw [Real.rpow_def_of_pos (by linarith), ht, Real.log_pow]
    congr 1; simp only [S21.Scales.g]; ring
  rw [hexp]
  have hpow : (s.P i₀) ^ (-θ) * (s.P i₁) ^ (θ - 1) ≤ (s.P i₀)⁻¹ * t ^ (θ - 1) := by
    have hq : s.P i₀ * t ≤ s.P i₁ := by
      rw [hP0, hP1]
      calc a * r * l * t = a * (r * t) * l := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (s.P i₀) ^ (-θ) * (s.P i₀ * t) ^ (θ - 1) := by
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith)
      _ = (s.P i₀) ^ (-θ + (θ - 1)) * t ^ (θ - 1) := by
          rw [Real.mul_rpow hA0.le (by linarith), Real.rpow_add hA0]; ring
      _ = _ := by rw [show -θ + (θ - 1) = -1 by ring, Real.rpow_neg_one]
  have hfac : Real.log (s.P i₁ + 2) + 2 / (1 - θ) ≤ M * l' := by
    have : 2 / (1 - θ) ≤ 2 / (1 - θ) * l' := le_mul_of_one_le_right (by positivity) (by linarith)
    simp only [M]; linarith
  have hκ' : l' / l ≤ 1 / κ := by
    rw [div_le_div_iff₀ hl0 hκ]; linarith
  calc _ ≤ K * (M * l') * ((s.P i₀)⁻¹ * t ^ (θ - 1)) := by gcongr
    _ = r⁻¹ * (K * M / a) * (l' / l) * t ^ (θ - 1) := by rw [hP0]; field_simp
    _ ≤ r⁻¹ * (K * M / a) * (1 / κ) * t ^ (θ - 1) := by gcongr
    _ = _ := by field_simp

end CriticalFK.P417
