import CriticalFK.P1257Disk
import CriticalFK.P322Ratios
import CriticalFK.I01StatementsOrdinaryQuantiles

/-! P1257: the units of one disk (`scale A (C B)`, `log (C B)`, bands below `C B`) against the
units of the sphere (`b n`, `log n`, bands below `B`). -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P1257
open I01 S19

theorem unit_tendsto : Tendsto (fun n : ℕ => S03.B (n+1)) atTop atTop :=
  P70.B_tendsto.comp (tendsto_add_atTop_nat 1)

theorem log_unit : ∀ᶠ n : ℕ in atTop, Real.log (n+1) ≤ 3 * Real.log (S03.B (n+1)) := by
  have h := P322.log_B.comp (tendsto_add_atTop_nat 1)
  filter_upwards [h.eventually_const_lt (show (1/3:ℝ) < 1/2 by norm_num),
    eventually_ge_atTop 1] with n hn h1
  have h3 : 0 < Real.log ((n+1 : ℕ) : ℝ) :=
    Real.log_pos (by push_cast; exact_mod_cast (by omega : 1 < n+1))
  simp only [Function.comp] at hn
  rw [lt_div_iff₀ h3] at hn
  push_cast at hn h3
  linarith

theorem index_shift {C x : ℝ} (hC : 1 ≤ C) (hx : 1 ≤ x) :
    ∃ s ≤ ⌈Real.log C / Real.log 2⌉₊, S18.dyadicIndex (C * x) = S18.dyadicIndex x + s := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ Real.log C / Real.log 2 := div_nonneg (Real.log_nonneg hC) h2.le
  have ha : 0 ≤ Real.log x / Real.log 2 := div_nonneg (Real.log_nonneg hx) h2.le
  have e : Real.log (C*x) / Real.log 2 = Real.log x / Real.log 2 + Real.log C / Real.log 2 := by
    rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h0 : 0 ≤ ⌊Real.log x / Real.log 2⌋ := Int.floor_nonneg.2 ha
  have h1 : ⌊Real.log x / Real.log 2⌋ ≤ ⌊Real.log (C*x) / Real.log 2⌋ :=
    Int.floor_mono (by rw [e]; linarith)
  have h3 : ⌊Real.log (C*x) / Real.log 2⌋ ≤
      ⌊Real.log x / Real.log 2⌋ + (⌈Real.log C / Real.log 2⌉₊ : ℤ) := by
    rw [← Int.floor_add_natCast, e]
    exact Int.floor_mono (by linarith [Nat.le_ceil (Real.log C / Real.log 2)])
  unfold S18.dyadicIndex
  exact ⟨(⌊Real.log (C*x) / Real.log 2⌋).toNat - (⌊Real.log x / Real.log 2⌋).toNat,
    by omega, by omega⟩

theorem index_large (J : ℕ) {x : ℝ} (hx : (2:ℝ)^J ≤ x) : J ≤ S18.dyadicIndex x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (J:ℝ) ≤ Real.log x / Real.log 2 := by
    rw [le_div_iff₀ h2, ← Real.log_pow]; exact Real.log_le_log (by positivity) hx
  have : (J:ℤ) ≤ ⌊Real.log x / Real.log 2⌋ := Int.le_floor.2 (by exact_mod_cast h)
  unfold S18.dyadicIndex; omega

/-- The scale at `C B` is at most a constant times the metric unit of the sphere. -/
theorem scale_const (hU : I01.U9_6c) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, S18.scale A (C * S03.B (n+1)) ≤ K * b n := by
  obtain ⟨ξ, D, hD⟩ := S02.criticalMetricExists_proved
  have hx : 0 < ξ.val := ξ.2
  obtain ⟨M, d, slack, hM, -, -, -, ht⟩ :=
    hU fixedLevels fixedLevels_positive ξ D hD
  obtain ⟨m, J, -, hJ⟩ := ht (ξ.val/2) (half_pos hx) (half_lt_self hx)
  have hpos : ∀ j, 0 < A j := fun j => S18.A_pos ..
  have step : ∀ s i, J ≤ i → A (i+s) ≤ M^s * A i := by
    intro s i hi
    induction s with
    | zero => simp
    | succ s ih =>
      have h : A (i+s+1) / A (i+s+1-1) < M := (hJ (i+s+1) (by omega)).2.2.2.1
      rw [Nat.add_sub_cancel, div_lt_iff₀ (hpos _)] at h
      calc A (i+(s+1)) ≤ M * A (i+s) := h.le
        _ ≤ M * (M^s * A i) := by gcongr
        _ = _ := by ring
  refine ⟨M^⌈Real.log C / Real.log 2⌉₊, by positivity, ?_⟩
  filter_upwards [unit_tendsto.eventually_ge_atTop ((2:ℝ)^J)] with n hn
  obtain ⟨s, hs, e⟩ := index_shift hC ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hn)
  change A _ ≤ _ * A _
  rw [e]
  exact (step s _ (index_large J hn)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM.le hs) (hpos _).le)

/-- The metric unit grows at least like the power `1/8` of the perimeter unit. -/
theorem unit_power (hE : I01.E9_13_actual) :
    ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop, c₀ * S03.B (n+1) ^ (1/8 : ℝ) ≤ b n := by
  obtain ⟨ξ, hξ, hξ4⟩ := exists_criticalExponent S02.criticalMetricExists_proved
    (S19.L10_1_of (P386.MedianExponentBound_of P383.U10_1_coldboxes_of))
  obtain ⟨c₀, hc, h⟩ := scale_growth hE hξ (σ := 1/8) (by norm_num) (by linarith)
  refine ⟨c₀, hc, ?_⟩
  filter_upwards [unit_tendsto.eventually_ge_atTop 1] with n hn
  exact h _ hn

/-- The band below `B` is at most the band below `C B`. -/
theorem band_shift {B C : ℝ} {k q : ℕ} (hB : 0 < B) (hC : 1 ≤ C)
    (h : InPerimeterBand (C*B) k q) : ⌊Real.log (B/q)⌋₊ ≤ k := by
  have hq : (0:ℝ) < q := by exact_mod_cast h.1
  refine Nat.lt_succ_iff.1 ((Nat.floor_lt' (Nat.succ_ne_zero k)).2 ?_)
  rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hq]
  have h1 := h.2.1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h1
  push_cast
  nlinarith

theorem band_in {P : ℝ} {q : ℕ} (hq : 0 < q) (hP : 0 < P) (h : (q:ℝ) ≤ P) :
    ∃ k, InPerimeterBand P k q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : 0 ≤ Real.log (P / q) := Real.log_nonneg ((one_le_div hq0).2 h)
  have e : (q : ℝ) = P * Real.exp (-Real.log (P / q)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  refine ⟨⌊Real.log (P / q)⌋₊, hq, ?_, ?_⟩
  · conv_rhs => rw [e]
    have := Nat.lt_floor_add_one (Real.log (P / q))
    gcongr
  · conv_lhs => rw [e]
    have := Nat.floor_le h0
    gcongr

/-- A logarithmic cost is below the decayed unit in every band which occurs. -/
theorem log_small (hE : I01.E9_13_actual) (D : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q →
    D * Real.log (S03.B (n+1)) ≤
      b n * Real.exp (-(⌊Real.log (S03.B (n+1) / q)⌋₊ : ℝ)/16) := by
  obtain ⟨c₀, hc, hg⟩ := unit_power hE
  have h1 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).bound
    (show 0 < c₀ / (|D|+1) by positivity)
  filter_upwards [hg, unit_tendsto.eventually h1, unit_tendsto.eventually_ge_atTop 1]
    with n hg h1 hB q hq
  set B := S03.B (n+1)
  have hB0 : 0 < B := by linarith
  have hl : 0 ≤ Real.log B := Real.log_nonneg hB
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg hB0.le _), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h1
  have hk : (⌊Real.log (B/q)⌋₊ : ℝ) ≤ Real.log B := by
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h3 : Real.log (B/q) ≤ Real.log B :=
      Real.log_le_log (by positivity) (div_le_self hB0.le hq1)
    exact (Nat.cast_le.2 (Nat.floor_mono h3)).trans (Nat.floor_le hl)
  have he : B ^ (-(1/16) : ℝ) ≤ Real.exp (-(⌊Real.log (B/q)⌋₊ : ℝ)/16) := by
    rw [Real.rpow_def_of_pos hB0]; apply Real.exp_le_exp.2; linarith
  have e : B ^ (1/8 : ℝ) * B ^ (-(1/16) : ℝ) = B ^ (1/16 : ℝ) := by
    rw [← Real.rpow_add hB0]; norm_num
  have hb : 0 ≤ b n := (S18.A_pos ..).le
  calc D * Real.log B ≤ Real.log B * (|D|+1) := by nlinarith [le_abs_self D]
    _ ≤ c₀ * B ^ (1/16 : ℝ) := h1
    _ = (c₀ * B ^ (1/8 : ℝ)) * B ^ (-(1/16) : ℝ) := by rw [mul_assoc, e]
    _ ≤ _ := mul_le_mul hg he (Real.rpow_nonneg hB0.le _) hb

end CriticalFK.P1257
