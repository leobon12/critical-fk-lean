import CriticalFK.F10Proofs

/-! A range-bin envelope valid even for atypical allocations. The missing
inverse-scale factor is recovered from the exponentially small binomial mass. -/
noncomputable section
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P420
open F10

theorem coarse_range (p : ℝ) (hp : 0 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s n : ℕ, 8 ≤ s → n ≤ s →
      ∀ (y : ℤ) (B : ℝ), 1 ≤ B →
        wordMass rawWeight n (fun v => partialSum v n = y ∧
          B * chunkScale s / 2 < F10.oscillation v) ≤ ENNReal.ofReal (C * B^(-p)) := by
  obtain ⟨A, hA, hmgf⟩ := truncated_mgf_logarithmic
  obtain ⟨T, hT, htail⟩ := rawWeight_tail_supremum
  let a : ℝ := (p + 2) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hpa : p < 2 * a := by dsimp [a]; linarith
  let d : ℝ := 1 / (4 * Real.pi ^ 2)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨J, hJ, hexp⟩ := range_cutoff_exponential_bound ha ha1 hp hA.le hd
  let L : ℝ := 4 * T * (5 + 2 / (2*a-p))
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L+4*J, by positivity, fun s n hs hns y B hB => ?_⟩
  have hsr : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hnnon : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnle : (n : ℝ) ≤ s := by exact_mod_cast hns
  let N := ⌊(s : ℝ) * Real.log s * B^a⌋₊
  obtain ⟨hN1, hNlo, hNhi, hNlog⟩ := range_cutoff_geometry hsr hB ha ha1.le
  let K : ℝ := A * Real.log ((N : ℝ)+2) / N
  have hK : 0 ≤ K := by
    have : 0 ≤ Real.log ((N : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    dsimp [K]; positivity
  let H : ℝ := d * (s : ℝ) * Real.log s * B
  have hH : 0 ≤ H := by
    have : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    dsimp [H]; positivity
  have hheight : 4*H = B*chunkScale s/2 := by dsimp [H, d, chunkScale]; ring
  have hsum : n/2 + (n-n/2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hcut := raw_pointMass_range_cutoff hN1 hK
    (fun θ hθ => hmgf N hN1 θ hθ) (n/2) (n-n/2) y hH 1
    (ENNReal.ofReal (T*(Real.log ((N : ℝ)+2)+1)/(N : ℝ)^2))
    (fun z => wordMass_le_one rawWeight rawWeight_sum _ _)
    (fun z => wordMass_le_one rawWeight rawWeight_sum _ _) (htail N hN1)
  rw [hsum, hheight, mul_one] at hcut
  have hb := range_cutoff_tail_bound hsr hnnon hnle hB ha ha1.le hpa hT.le
  have he := hexp s n B hsr hnnon hnle hB
  have hl : 1 ≤ (s : ℝ)*Real.log s := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < s)
    have hs0 : (s : ℝ) ≠ 0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ s)
    rw [mul_sub, mul_one, mul_inv_cancel₀ hs0] at hmul
    linarith
  have hbig : (n : ℝ≥0∞) * ENNReal.ofReal
      (T*(Real.log ((N : ℝ)+2)+1)/(N : ℝ)^2) ≤ ENNReal.ofReal (L*B^(-p)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnnon]
    apply ENNReal.ofReal_le_ofReal
    exact hb.trans (mul_le_mul_of_nonneg_right (div_le_self hL.le hl) (by positivity))
  calc
    _ ≤ _ := hcut
    _ ≤ ENNReal.ofReal (L*B^(-p)) + 4*ENNReal.ofReal (J*B^(-p)) :=
      add_le_add hbig (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal he))
    _ = ENNReal.ofReal ((L+4*J)*B^(-p)) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

theorem chunkScale_double {s : ℕ} (hs : 2 ≤ s) : chunkScale (2*s) ≤ 4*chunkScale s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlog : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) (by exact_mod_cast hs)
  unfold chunkScale
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hs0.ne']
  have hc : 0 ≤ 2/Real.pi^2*(s : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog hc]

/-- No lower bound on the number of thinned moves is needed here. -/
theorem coarse_bin (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s n : ℕ, 4 ≤ s → n ≤ s →
      ∀ y k, chunkMass s n y k ≤ ENNReal.ofReal (C*((2 : ℝ)^k)^(-1-β)) := by
  obtain ⟨C, hC, hb⟩ := coarse_range (1+β) (by linarith) (by linarith)
  let p : ℝ := 1+β
  have hp : 0 < p := by dsimp [p]; linarith
  refine ⟨(1+C)*4^p, by positivity, fun s n hs hn y k => ?_⟩
  let B : ℝ := 2^k
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB0 : 0 < B := by positivity
  have hexp : -1-β = -p := by dsimp [p]; ring
  rw [hexp]
  change chunkMass s n y k ≤ ENNReal.ofReal ((1+C)*4^p*B^(-p))
  by_cases hsmall : B ≤ 4
  · refine (wordMass_le_one rawWeight rawWeight_sum n _).trans ?_
    have hr := Real.rpow_le_rpow_of_nonpos hB0 hsmall (by linarith : -p ≤ 0)
    have hp4 : (4 : ℝ)^p * 4^(-p) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
    have hprod := mul_le_mul_of_nonneg_left hr (show 0 ≤ (4 : ℝ)^p by positivity)
    rw [hp4] at hprod
    have hreal : 1 ≤ (1+C)*4^p*B^(-p) := by nlinarith
    simpa using ENNReal.ofReal_le_ofReal hreal
  · have hk : k ≠ 0 := by intro hk; simp [B, hk] at hsmall
    have hB4 : 1 ≤ B/4 := by linarith
    have hsc : 0 ≤ chunkScale s := by
      unfold chunkScale
      have : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
      positivity
    have hcomp : (B/4)*chunkScale (2*s)/2 ≤ B*chunkScale s/2 := by
      have := mul_le_mul_of_nonneg_left (chunkScale_double (show 2 ≤ s by omega))
        (show 0 ≤ B/8 by positivity)
      nlinarith
    calc
      _ ≤ wordMass rawWeight n (fun v => partialSum v n = y ∧
          (B/4)*chunkScale (2*s)/2 < F10.oscillation v) := by
        apply wordMass_mono
        intro v hv
        exact ⟨hv.1, lt_of_le_of_lt hcomp (hv.2.2.resolve_left hk)⟩
      _ ≤ ENNReal.ofReal (C*(B/4)^(-p)) := hb (2*s) n (by omega) (by omega) y (B/4) hB4
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.div_rpow hB0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          div_inv_eq_mul]
        have h0 : 0 ≤ (4 : ℝ)^p * B^(-p) := by positivity
        nlinarith

end CriticalFK.P420
