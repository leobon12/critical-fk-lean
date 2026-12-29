import CriticalFK.P421RawLaw

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P421

def wordMaximum {n : ℕ} (v : Fin n → S08.RawMove) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n+1) => ‖S08.wordVector v j‖)

lemma wordMaximum_nonneg {n : ℕ} (v : Fin n → S08.RawMove) : 0 ≤ wordMaximum v := by
  exact (norm_nonneg (S08.wordVector v 0)).trans
    (Finset.le_sup' (fun j : Fin (n+1) => ‖S08.wordVector v j‖) (Finset.mem_univ 0))

lemma lt_wordMaximum {n : ℕ} {v : Fin n → S08.RawMove} {x : ℝ} :
    x < wordMaximum v ↔ ∃ j ≤ n, x < ‖S08.wordVector v j‖ := by
  simp only [wordMaximum, Finset.lt_sup'_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by omega, hj⟩
  · rintro ⟨j, hj, hv⟩
    exact ⟨⟨j, by omega⟩, hv⟩

/-- Truncation at the height of the maximum gives a tail with the same
logarithmic loss as the increment distribution. -/
lemma wordMaximum_tail {w : ℤ → ℝ} (h : P33.LogTail w) {x C : ℝ}
    (hx : 0 < x) (n : ℕ)
    (hb : ∀ s, |∫ a, P33.trunc x s a ∂P33.moveLaw w| ≤ C)
    (hn : n * C ≤ x / 2) :
    P33.wordLaw w n {v | x < wordMaximum v} ≤
      ENNReal.ofReal (9 * n * ∫ a, P33.cap x a ∂P33.moveLaw w) := by
  let E : F14.Side → Set (Fin n → S08.RawMove) := fun s =>
    {v | ∃ j ≤ n, 2 * (x / 2) ≤
      |∑ i : Fin n, if i.val < j then P33.trunc x s (v i) else 0|}
  have hsub : {v : Fin n → S08.RawMove | x < wordMaximum v} ⊆
      {v | ∃ i, x < |((v i).2 : ℝ)|} ∪ (E .left ∪ E .right) := by
    intro v hv
    obtain ⟨j, hj, hv⟩ := lt_wordMaximum.mp hv
    by_cases hbig : ∃ i, x < |((v i).2 : ℝ)|
    · exact Or.inl hbig
    · push Not at hbig
      rw [P33.wordVector_trunc hbig, Prod.norm_def, lt_max_iff] at hv
      rcases hv with hv | hv
      · exact Or.inr (Or.inl ⟨j, hj, by simp only [Real.norm_eq_abs] at hv; linarith⟩)
      · exact Or.inr (Or.inr ⟨j, hj, by simp only [Real.norm_eq_abs] at hv; linarith⟩)
  have hmean (s) : n * |∫ a, P33.trunc x s a ∂P33.moveLaw w| ≤ x / 2 :=
    (mul_le_mul_of_nonneg_left (hb s) (Nat.cast_nonneg n)).trans hn
  have hq : 0 ≤ ∫ a, P33.cap x a ∂P33.moveLaw w :=
    integral_nonneg (P33.cap_nonneg x)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (P33.big_jump h hx n)
      ((measure_union_le _ _).trans (add_le_add
        (P33.trunc_max h hx .left n (half_pos hx) (hmean _))
        (P33.trunc_max h hx .right n (half_pos hx) (hmean _))))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : n * (x^2 * ∫ a, P33.cap x a ∂P33.moveLaw w) / (x/2)^2 =
      4 * n * ∫ a, P33.cap x a ∂P33.moveLaw w := by
    field_simp
    ring
  rw [he]
  ring_nf
  rfl

/-- One threshold controls every dyadic tail, uniformly in the word length.
This is the uniform integrability input, not merely a bound at one exponent. -/
theorem wordMaximum_dyadic_tail {w : ℤ → ℝ} (h : P33.LogTail w) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
    ∀ P : ℝ, B ≤ P → ∀ n : ℕ, n * C ≤ P / 2 →
    ∀ k : ℕ, P33.wordLaw w n {v | (2:ℝ)^k * P < wordMaximum v} ≤
      ENNReal.ofReal (720 * (n * Real.log P / P) *
        ((k:ℝ) + 1) / (2:ℝ)^k) := by
  obtain ⟨B, hB⟩ := h.integral_cap_le
  obtain ⟨C, hC, hmean⟩ := h.trunc_mean
  refine ⟨max B (Real.exp 1), ?_, C+1, by linarith, fun P hP n hn k => ?_⟩
  · exact (Real.one_le_exp_iff.mpr zero_le_one).trans (le_max_right _ _)
  have hp1 : 1 < P := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le
    ((le_max_right _ _).trans hP)
  have hp0 : 0 < P := by linarith
  have hlog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hp0).mpr
    ((le_max_right _ _).trans hP)
  have hk : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hp : P ≤ 2^k * P := by nlinarith
  have hx : 0 < (2:ℝ)^k * P := by positivity
  refine (wordMaximum_tail h hx n (hmean _ hx)
    ((show (n:ℝ)*C ≤ P/2 by nlinarith [Nat.cast_nonneg (α := ℝ) n]).trans (by linarith))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have H := hB (2^k * P) (((le_max_left _ _).trans hP).trans hp) (hp1.trans_le hp)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hl : Real.log (2^k * P) ≤ ((k:ℝ)+1) * Real.log P := by
    rw [Real.log_mul (by positivity) hp0.ne', Real.log_pow]
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  calc
    _ ≤ 9 * n * (80 * (Real.log (2^k * P) / (2^k * P))) := by gcongr
    _ ≤ 9 * n * (80 * (((k:ℝ)+1) * Real.log P / (2^k * P))) := by gcongr
    _ = _ := by ring

end CriticalFK.P421
