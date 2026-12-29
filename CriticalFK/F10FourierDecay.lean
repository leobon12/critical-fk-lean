import CriticalFK.F10CosineBlock

/-! Small-frequency logarithmic decay and aperiodicity away from zero. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace CriticalFK.F10

theorem raw_charFun_norm_le_exp {t b : ℝ}
    (hb : b ≤ 1 - (charFun (latticeLaw rawPMF) t).re) :
    ‖charFun (latticeLaw rawPMF) t‖ ≤ Real.exp (-(rawWeight 0).toReal * b) := by
  have hs := raw_charFun_norm_square t
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * (rawWeight 0).toReal by positivity)
  have ha : ‖charFun (latticeLaw rawPMF) t‖ ≤ 1 - (rawWeight 0).toReal * b := by
    nlinarith [sq_nonneg (‖charFun (latticeLaw rawPMF) t‖ - 1)]
  exact ha.trans (by simpa only [sub_eq_add_neg, neg_mul, add_comm] using
    Real.add_one_le_exp (-(rawWeight 0).toReal * b))

theorem reciprocal_floor_log_bound {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    let N := ⌊1 / t⌋₊
    2 ≤ N ∧ 1 / 2 ≤ t * N ∧ t * N ≤ 1 ∧
      (t * Real.log (1 / t)) / 2 ≤ Real.log N / N := by
  dsimp only
  let N := ⌊1 / t⌋₊
  have hr : (4 : ℝ) ≤ 1 / t := (le_div_iff₀ ht).mpr (by linarith)
  have hfloor : (N : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hfloor' : 1 / t < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN2 : 2 ≤ N := by
    exact Nat.le_floor (by linarith : (2 : ℝ) ≤ 1 / t)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hhalf : (1 / t) / 2 ≤ (N : ℝ) := by linarith
  have hprod : t * (N : ℝ) ≤ 1 := by
    have := (le_div_iff₀ ht).mp hfloor
    linarith
  have hprod' : 1 / 2 ≤ t * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hhalf ht.le
    field_simp at this
    nlinarith
  have hsq : 1 / t ≤ (N : ℝ) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 / t) hsq
  rw [Real.log_pow] at hlog
  have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by linarith)
  refine ⟨hN2, hprod', hprod, ?_⟩
  apply (le_div_iff₀ hNp).mpr
  have hh := mul_le_mul_of_nonneg_left hprod hlog0
  nlinarith

theorem raw_charFun_small_decay : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
    ∀ t : ℝ, 0 < t → t ≤ δ →
      ‖charFun (latticeLaw rawPMF) t‖ ≤ Real.exp (-c * t * Real.log (1 / t)) := by
  obtain ⟨N₀, hN₀, hlower⟩ := rawWeight_eventual_lower
  let A : ℝ := (1 / Real.pi ^ 2) * (1 - Real.cos (1 / 2)) / 4
  have hA : 0 < A := by dsimp [A]; exact div_pos (mul_pos (by positivity) cosine_half_gap_pos) (by norm_num)
  let δ : ℝ := 1 / ((N₀ : ℝ) + 4)
  have hdpos : 0 < δ := by dsimp [δ]; positivity
  have hd4 : δ ≤ 1 / 4 := by
    dsimp [δ]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) N₀]
  refine ⟨(rawWeight 0).toReal * A / 2, δ, div_pos (mul_pos rawWeight_zero_pos hA) (by norm_num),
    hdpos, hd4, ?_⟩
  intro t ht htd
  let N := ⌊1 / t⌋₊
  obtain ⟨hN2, hlo, hhi, hlog⟩ := reciprocal_floor_log_bound ht (htd.trans hd4)
  have hNge : N₀ ≤ N := by
    apply Nat.le_floor
    have htA : t * ((N₀ : ℝ) + 4) ≤ 1 := (le_div_iff₀ (by positivity)).mp htd
    apply (le_div_iff₀ ht).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hb := raw_charFun_defect_block (c := 1 / Real.pi ^ 2) (by positivity) hN2 ht.le hlo hhi
    (fun n hn => hlower n (hNge.trans hn))
  have hlow : (A / 2) * t * Real.log (1 / t) ≤
      1 - (charFun (latticeLaw rawPMF) t).re := by
    have h := mul_le_mul_of_nonneg_left hlog hA.le
    dsimp only [A] at *
    nlinarith
  convert! raw_charFun_norm_le_exp hlow using 1
  congr 1
  ring

theorem raw_charFun_defect_atom_one (t : ℝ) :
    (rawWeight 1).toReal * (1 - Real.cos t) ≤ 1 - (charFun (latticeLaw rawPMF) t).re := by
  rw [raw_charFun_defect]
  have h := Summable.le_tsum (raw_cosine_defect_summable t) (1 : ℤ)
    (fun z _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (Real.cos_le_one _)))
  simpa using h

theorem raw_charFun_away_decay {δ : ℝ} (hd : 0 < δ) (hdpi : δ ≤ Real.pi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℝ, δ ≤ t → t ≤ Real.pi →
      ‖charFun (latticeLaw rawPMF) t‖ ≤ ρ := by
  let b := (rawWeight 1).toReal * (1 - Real.cos δ)
  have hb : 0 < b := by
    apply mul_pos rawWeight_one_pos
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0) hdpi hd
    rw [Real.cos_zero] at h
    linarith
  refine ⟨Real.exp (-(rawWeight 0).toReal * b), Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos rawWeight_zero_pos) hb
  · intro t hdt htpi
    apply raw_charFun_norm_le_exp
    apply le_trans _ (raw_charFun_defect_atom_one t)
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hd.le htpi hdt
    linarith

end CriticalFK.F10
