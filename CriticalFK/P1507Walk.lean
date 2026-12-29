import CriticalFK.P33Maximal
import CriticalFK.P33LLT
import CriticalFK.P33PrefixLaw

/-! P1507. Bounds for one coordinate and for both coordinates of the walk at a given time, in the
form `C / (n log P)` and `C / (n log P)²`, valid down to the times `P^(1/8)`. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P1507
open P33

variable {w : ℤ → ℝ}

/-- The coordinate of a displacement on the side s. -/
def co : F14.Side → ℤ × ℤ → ℤ
  | .left, z => z.1
  | .right, z => z.2

lemma char_co (h : LogTail w) (n : ℕ) (s : F14.Side) (θ : ℝ) :
    ∫ v, ph (θ * co s (S12.integerEndpoint v)) ∂wordLaw w n = (1 / 2 + symb w θ) ^ n := by
  cases s
  · have := h.char_word n (θ, 0)
    simp only [zero_mul, add_zero, h.symb_zero] at this
    rw [add_comm (1 / 2 : ℂ), ← this]; rfl
  · have := h.char_word n (0, θ)
    simp only [zero_mul, zero_add, h.symb_zero] at this
    rw [← this]; rfl

/-- Mass of one value of one coordinate. -/
def coMass (w : ℤ → ℝ) (n : ℕ) (s : F14.Side) (k : ℤ) : ℝ :=
  (wordLaw w n {v | co s (S12.integerEndpoint v) = k}).toReal

lemma coMass_le (h : LogTail w) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ n : ℕ, a ≤ duration P n →
      ∀ s k, coMass w n s k ≤ C / P := by
  obtain ⟨c, hc, H⟩ := h.symb_decay
  have hca : 0 < c * a := by positivity
  have hI := integrable_major hca
  have hI0 : 0 ≤ ∫ u, major (c * a) u := integral_nonneg fun u => major_nonneg _ _
  refine ⟨(∫ u, major (c * a) u) + 1, by linarith, fun P hP n hn s k => ?_⟩
  have hP0 : 0 < P := by linarith
  have := h.isProbabilityMeasure_word n
  have hinv := inversion_one (wordLaw w n) (S := fun v => co s (S12.integerEndpoint v))
    (measurable_of_countable _) k
  have hpt : ∀ θ ∈ torus, ‖(∫ v, ph (θ * co s (S12.integerEndpoint v)) ∂wordLaw w n) *
      ph (-(θ * k))‖ ≤ major (c * a) (P * θ) := by
    intro θ hθ
    have hθ' : |θ| ≤ Real.pi := abs_le.2 hθ
    have e : P * θ / P = θ := by field_simp
    rw [char_co h, norm_mul, norm_ph, mul_one, norm_pow]
    have h1 : ‖(1 / 2 : ℂ) + symb w θ‖ ≤ Real.exp (-(c * rate θ)) := by
      have h2 := norm_add_le (1 / 2 : ℂ) (symb w θ)
      have h3 := H θ hθ'
      have h4 := Real.add_one_le_exp (-(c * rate θ))
      have h5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    have h6 := exp_rate_le_major (u := P * θ) hc ha hP hn (by rwa [e])
    rw [e] at h6
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 n).trans (le_trans (le_of_eq ?_) h6)
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hIP : Integrable fun θ => major (c * a) (P * θ) := hI.comp_mul_left' hP0.ne'
  have hb : ‖∫ θ in torus, (∫ v, ph (θ * co s (S12.integerEndpoint v)) ∂wordLaw w n) *
      ph (-(θ * k))‖ ≤ P⁻¹ * ∫ u, major (c * a) u := by
    refine (norm_integral_le_of_norm_le hIP.integrableOn
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hpt))).trans ?_
    refine (setIntegral_le_integral hIP (Eventually.of_forall fun _ => major_nonneg _ _)).trans ?_
    rw [Measure.integral_comp_mul_left (fun u => major (c * a) u) P, abs_of_pos (inv_pos.2 hP0),
      smul_eq_mul]
  have h7 := congrArg norm hinv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] at h7
  have h8 : coMass w n s k ≤ 1 * (P⁻¹ * ∫ u, major (c * a) u) := by
    unfold coMass
    rw [h7]
    exact mul_le_mul inv_two_pi_le hb (norm_nonneg _) zero_le_one
  rw [one_mul, inv_mul_eq_div] at h8
  exact h8.trans (by gcongr; linarith)

/-- The scale `n log P` has the time `n` of order one, as soon as `n ≥ P^(1/8)`. -/
lemma clock {P : ℝ} (hP : Real.exp 1 ≤ P) {n : ℕ} (hn : P ≤ (n : ℝ) ^ 8) :
    1 < n * Real.log P * 2 ∧ 1 / (32 * Real.pi ^ 2) ≤ duration (n * Real.log P * 2) n := by
  have hP0 : 0 < P := (Real.exp_pos 1).trans_le hP
  have hl : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).2 hP
  have he := Real.exp_one_gt_d9
  have hn1 : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · norm_num at hn; linarith
    · exact_mod_cast h0
  have hQ : (n : ℝ) ≤ n * Real.log P * 2 := by nlinarith
  have hQ1 : 1 < n * Real.log P * 2 := by nlinarith
  refine ⟨hQ1, ?_⟩
  have hL : Real.log P ≤ 8 * Real.log (n * Real.log P * 2) := by
    calc _ ≤ Real.log ((n : ℝ) ^ 8) := Real.log_le_log hP0 hn
      _ = 8 * Real.log n := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by gcongr
  have hQL := Real.log_pos hQ1
  have hpi := Real.pi_pos
  unfold duration F05.peelingTime
  rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ (n : ℝ) * Real.pi ^ 2 by positivity)]

lemma local_bounds (h : LogTail w) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, Real.exp 1 ≤ P → ∀ n : ℕ,
    P ≤ (n : ℝ) ^ 8 → (∀ s k, coMass w n s k ≤ C / (n * Real.log P)) ∧
      ∀ z, endMass w n z ≤ C / (n * Real.log P) ^ 2 := by
  have ha : 0 < 1 / (32 * Real.pi ^ 2) := by positivity
  obtain ⟨C₁, h1, H1⟩ := coMass_le h ha
  obtain ⟨C₂, h2, H2⟩ := h.joint_mass_le_all ha
  refine ⟨C₁ + C₂, by positivity, fun P hP n hn => ?_⟩
  obtain ⟨hQ, hd⟩ := clock hP hn
  have hQ0 : 0 < n * Real.log P := by linarith
  constructor
  · intro s k
    refine (H1 _ hQ n hd s k).trans ?_
    rw [div_le_div_iff₀ (by linarith) hQ0]
    nlinarith
  · intro z
    refine (H2 _ hQ n hd z).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 < (n * Real.log P) ^ 2 := by positivity
    nlinarith [mul_pos h1 h0, mul_pos h2 h0]

end CriticalFK.P1507
