import CriticalFK.P06Definitions

/-! The discrete ballot estimate with a Gaussian initial correction.
We truncate that correction at a logarithmic level, then apply the
three-piece discrete ballot estimate. No interpolation of paths is used. -/

noncomputable section
open MeasureTheory ProbabilityTheory PositiveQMetric Set
open scoped RealInnerProductSpace

namespace CriticalFK.P06
open SubcriticalLimit.Mx NonposCharge.Proofs

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem walk_zero_ae (hW : IsWhiteNoise P W)
    {s : ℕ → WhiteNoiseIndex d} {n : ℕ} (hs : IsWalk s n) :
    ∀ᵐ ω ∂P, W (s 0) ω = 0 := by
  have h := hW.ae_eq_zero_of_norm_eq_zero (fun _ : Unit => s 0)
    (fun _ => 1) (by
      have : ‖s 0‖ ^ 2 = 0 := by rw [hs.norm_sq (Nat.zero_le _), Nat.cast_zero]
      simpa using this)
  filter_upwards [h] with ω hω
  simpa using hω

theorem corrected_ballot_truncate (hW : IsWhiteNoise P W)
    {s : ℕ → WhiteNoiseIndex d} {n : ℕ} (hs : IsWalk s n) (hn : 3 ≤ n)
    (f : WhiteNoiseIndex d) {y j T A : ℝ} (hy : 0 ≤ y) (hT : 0 ≤ T)
    (hA : 2 ≤ A) (hAn : 2 * Real.log n ≤ A)
    (hsize : y + |j| + 1 + T + ‖f‖ ^ 2 ≤ A) :
    P.real (ballotEvent (fun i ω =>
      -(Real.sqrt 2 * W (s i) ω) - W f ω - ‖f‖ ^ 2) n y j) ≤
      1920 * A ^ 3 / ((n : ℝ) * Real.sqrt n) + P.real {ω | T < |W f ω|} := by
  have := hW.isProbabilityMeasure
  have hq : 1 ≤ Real.sqrt 2 := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hsub : ∀ᵐ ω ∂P, ω ∈ ballotEvent (fun i ω =>
      -(Real.sqrt 2 * W (s i) ω) - W f ω - ‖f‖ ^ 2) n y j →
      ω ∈ {ω | (∀ k ≤ n, W (s k) ω ≤ 2 * A) ∧ |W (s n) ω| ≤ A} ∪
        {ω | T < |W f ω|} := by
    filter_upwards [walk_zero_ae hW hs] with ω hzero he
    by_cases ht : T < |W f ω|
    · exact Or.inr ht
    have hf := abs_le.1 (le_of_not_gt ht)
    have hlo := he.1.1
    have hup := he.1.2
    have hleft := neg_abs_le j
    have hright := le_abs_self j
    have hend : |W (s n) ω| ≤ A := by
      have hmul : |Real.sqrt 2 * W (s n) ω| ≤ A := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ‖f‖]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at hmul
      nlinarith [abs_nonneg (W (s n) ω)]
    refine Or.inl ⟨fun k hk => ?_, hend⟩
    by_cases hk0 : k = 0
    · simpa [hk0, hzero] using (show (0 : ℝ) ≤ 2 * A by linarith)
    by_cases hkn : k = n
    · subst k
      linarith [(abs_le.1 hend).2]
    have hb := he.2 k (by omega) (by omega)
    have hbound : Real.sqrt 2 * W (s k) ω ≤ A := by
      nlinarith [sq_nonneg ‖f‖, abs_nonneg j]
    by_cases hw : W (s k) ω ≤ 0
    · linarith
    · have : 0 ≤ W (s k) ω := (lt_of_not_ge hw).le
      nlinarith
  exact (real_le_of_ae hsub).trans
    ((measureReal_union_le _ _).trans
      (add_le_add (ballot_window hW hs hn hA hAn) le_rfl))

/-- A tail cutoff of size `2(B+1)D` costs at most `2/n²`. -/
theorem correction_tail (hW : IsWhiteNoise P W) {B D : ℝ}
    (hB : 0 ≤ B) (f : WhiteNoiseIndex d) (hf : ‖f‖ ≤ B)
    {n : ℕ} (hn : 1 ≤ n) (hD : 1 + Real.log n ≤ D) :
    P.real {ω | 2 * (B + 1) * D < |W f ω|} ≤ 2 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.2 hn)
  have hD0 : 0 ≤ D := by linarith
  have ht := noise_tail hW (by linarith : 0 < B + 1)
    (hf.trans (by linarith : B ≤ B + 1))
    (show 0 ≤ 2 * (B + 1) * D by positivity)
  have hreal := ENNReal.toReal_le_of_le_ofReal
    (show 0 ≤ 2 * Real.exp (-(2 * (B + 1) * D) ^ 2 / (2 * (B + 1) ^ 2)) by positivity) ht
  have hcancel : -(2 * (B + 1) * D) ^ 2 / (2 * (B + 1) ^ 2) = -2 * D ^ 2 := by
    field_simp
    <;> ring
  rw [hcancel] at hreal
  have hexp : Real.exp (-2 * D ^ 2) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [one_div, ← Real.exp_log (pow_pos hn0 2), ← Real.exp_neg, Real.log_pow]
    apply Real.exp_le_exp.2
    have : Real.log n ≤ D ^ 2 := by nlinarith [sq_nonneg (D - 1)]
    push_cast
    linarith
  refine hreal.trans ?_
  calc 2 * Real.exp (-2 * D ^ 2) ≤ 2 * (1 / (n : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

theorem corrected_ballot (hW : IsWhiteNoise P W) {B : ℝ} (hB : 0 ≤ B)
    (s : ℕ → WhiteNoiseIndex d) (f : WhiteNoiseIndex d) (hf : ‖f‖ ≤ B)
    (n : ℕ) (hn : 1 ≤ n) (hs : IsWalk s n) (y : ℝ) (hy : 0 ≤ y) (j : ℝ) :
    P.real (ballotEvent (fun i ω =>
      -(Real.sqrt 2 * W (s i) ω) - W f ω - ‖f‖ ^ 2) n y j) ≤
      (1920 * (B ^ 2 + 2 * B + 3) ^ 3 + 4) *
        (1 + y + |j| + Real.log (2 + (n : ℝ))) ^ 3 /
          ((n : ℝ) * Real.sqrt n) := by
  have := hW.isProbabilityMeasure
  set D := 1 + y + |j| + Real.log (2 + (n : ℝ)) with hDdef
  set K := B ^ 2 + 2 * B + 3 with hKdef
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hlog0 : 0 ≤ Real.log (2 + (n : ℝ)) := Real.log_nonneg (by linarith)
  have hlog : Real.log (n : ℝ) ≤ Real.log (2 + (n : ℝ)) :=
    Real.log_le_log hn0 (by linarith)
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [abs_nonneg j]
  have hDlog : 1 + Real.log (n : ℝ) ≤ D := by dsimp [D]; linarith [abs_nonneg j]
  have hK : 3 ≤ K := by dsimp [K]; nlinarith [sq_nonneg B]
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD1
  have hC : 4 ≤ 1920 * K ^ 3 + 4 := by nlinarith [show 0 ≤ K ^ 3 by positivity]
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  change _ ≤ (1920 * K ^ 3 + 4) * D ^ 3 / _
  by_cases hn3 : 3 ≤ n
  · have hf2 : ‖f‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
    have hsize : y + |j| + 1 + 2 * (B + 1) * D + ‖f‖ ^ 2 ≤ K * D := by
      have hb2 : B ^ 2 ≤ B ^ 2 * D := le_mul_of_one_le_right (sq_nonneg B) hD1
      have hbase : y + |j| + 1 ≤ D := by dsimp [D]; linarith
      dsimp [K]
      nlinarith
    have hb := corrected_ballot_truncate hW hs hn3 f hy
      (show 0 ≤ 2 * (B + 1) * D by positivity)
      (show 2 ≤ K * D by nlinarith)
      (show 2 * Real.log n ≤ K * D by nlinarith [Real.log_nonneg hn1]) hsize
    have ht := correction_tail hW hB f hf hn hDlog
    have hden : (n : ℝ) * Real.sqrt n ≤ (n : ℝ) ^ 2 := by
      have hr : Real.sqrt (n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨hn0.le, by nlinarith⟩
      nlinarith
    have ht' : 2 / (n : ℝ) ^ 2 ≤ 4 * D ^ 3 / ((n : ℝ) * Real.sqrt n) :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans
        (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    calc _ ≤ 1920 * (K * D) ^ 3 / ((n : ℝ) * Real.sqrt n) + 2 / (n : ℝ) ^ 2 :=
        hb.trans (add_le_add le_rfl ht)
      _ ≤ 1920 * (K * D) ^ 3 / ((n : ℝ) * Real.sqrt n) +
          4 * D ^ 3 / ((n : ℝ) * Real.sqrt n) := add_le_add le_rfl ht'
      _ = _ := by ring
  · have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    have hroot2 : Real.sqrt (n : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have hden4 : (n : ℝ) * Real.sqrt n ≤ 4 := by nlinarith
    have hnum : 4 ≤ (1920 * K ^ 3 + 4) * D ^ 3 :=
      hC.trans (le_mul_of_one_le_right (by positivity) hD3)
    exact measureReal_le_one.trans ((one_le_div (by positivity)).2 (hden4.trans hnum))

end CriticalFK.P06
