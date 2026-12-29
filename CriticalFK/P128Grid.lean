import CriticalFK.P128Band

/-! P128. U4.10-grid, p.50: one measurable event for all centres, bands and nearest-centre chains. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04 CriticalFK.S06

/-- The finitely many integers which can label a centre in `[-1,1]`. -/
def labels (n : ℕ) : Finset ℤ := Finset.Icc (-⌊Real.exp ((n : ℝ) + 4)⌋) ⌊Real.exp ((n : ℝ) + 4)⌋

lemma scale_mul_exp (n : ℕ) : scale n * Real.exp ((n : ℝ) + 4) = 1 := by
  rw [scale, ← Real.exp_add]; simp

lemma label_mem {n : ℕ} {k : ℤ} (h : (k : ℝ) * scale n ∈ Icc (-1 : ℝ) 1) : k ∈ labels n := by
  have hs : 0 < scale n := Real.exp_pos _
  have he := scale_mul_exp n
  have h0 := Real.exp_pos ((n : ℝ) + 4)
  have h1 : (k : ℝ) ≤ Real.exp ((n : ℝ) + 4) := by
    have := mul_le_mul_of_nonneg_right h.2 h0.le
    rwa [mul_assoc, he, mul_one, one_mul] at this
  have h2 : -(k : ℝ) ≤ Real.exp ((n : ℝ) + 4) := by
    have := mul_le_mul_of_nonneg_right h.1 h0.le
    rw [mul_assoc, he, mul_one] at this
    linarith
  refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h1⟩
  have : -k ≤ ⌊Real.exp ((n : ℝ) + 4)⌋ := Int.le_floor.2 (by push_cast; exact h2)
  omega

lemma card_labels (n : ℕ) : ((labels n).card : ℝ≥0∞) ≤ ENNReal.ofReal (3 * Real.exp ((n : ℝ) + 4)) := by
  have h0 : (1 : ℝ) ≤ Real.exp ((n : ℝ) + 4) := Real.one_le_exp (by positivity)
  have hf : (0 : ℤ) ≤ ⌊Real.exp ((n : ℝ) + 4)⌋ := Int.floor_nonneg.2 (by linarith)
  have hc : ((labels n).card : ℝ) ≤ 3 * Real.exp ((n : ℝ) + 4) := by
    have h1 : (((labels n).card : ℤ) : ℝ) = 2 * (⌊Real.exp ((n : ℝ) + 4)⌋ : ℝ) + 1 := by
      rw [labels, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      push_cast; ring
    have h2 := Int.floor_le (Real.exp ((n : ℝ) + 4))
    have h3 : ((labels n).card : ℝ) = (((labels n).card : ℤ) : ℝ) := by simp
    rw [h3, h1]; linarith
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hc

/-- All bad events at centres of the mesh. -/
def gridBad (γ θ y : ℝ) : Set PlaneField :=
  ⋃ n : ℕ, ⋃ k ∈ labels n, ⋃ j : ℕ,
    {h | (k : ℝ) * scale n ∈ Icc (-1 : ℝ) 1 ∧ h ∈ bandBad γ θ y n ((k : ℝ) * scale n) j}

/-- **Union bound** over scales, centres and bands. -/
lemma grid_union {γ θ y A : ℝ} {m : ℕ} (hA : 0 ≤ A)
    (hb : ∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ j : ℕ, pinnedLaw (bandBad γ θ y n x j) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 4))) * (ENNReal.ofReal A *
        (ENNReal.ofReal (scaleTerm m n) * ENNReal.ofReal (bandTerm m j)))) :
    pinnedLaw (gridBad γ θ y) ≤ ENNReal.ofReal
      (3 * A * ((∑' n, scaleTerm m n) * ∑' j, bandTerm m j)) := by
  have hSn : ∑' n, ENNReal.ofReal (scaleTerm m n) = ENNReal.ofReal (∑' n, scaleTerm m n) :=
    (ENNReal.ofReal_tsum_of_nonneg (scaleTerm_nonneg m) (scale_series m)).symm
  have hSj : ∑' j, ENNReal.ofReal (bandTerm m j) = ENNReal.ofReal (∑' j, bandTerm m j) :=
    (ENNReal.ofReal_tsum_of_nonneg (bandTerm_nonneg m) (band_series m)).symm
  have h1 : ∀ n : ℕ, pinnedLaw (⋃ k ∈ labels n, ⋃ j : ℕ,
      {h | (k : ℝ) * scale n ∈ Icc (-1 : ℝ) 1 ∧ h ∈ bandBad γ θ y n ((k : ℝ) * scale n) j}) ≤
      ENNReal.ofReal (3 * A) * ENNReal.ofReal (∑' j, bandTerm m j) *
        ENNReal.ofReal (scaleTerm m n) := fun n => by
    set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n : ℝ) + 4))) * (ENNReal.ofReal A *
        (ENNReal.ofReal (scaleTerm m n) * ENNReal.ofReal (∑' j, bandTerm m j))) with hB
    have h2 : ∀ k ∈ labels n, pinnedLaw (⋃ j : ℕ,
        {h | (k : ℝ) * scale n ∈ Icc (-1 : ℝ) 1 ∧ h ∈ bandBad γ θ y n ((k : ℝ) * scale n) j}) ≤ B := by
      intro k _
      refine (measure_iUnion_le _).trans ?_
      by_cases hk : (k : ℝ) * scale n ∈ Icc (-1 : ℝ) 1
      · refine (ENNReal.tsum_le_tsum fun j => (measure_mono fun h hh => hh.2).trans (hb n _ hk j)).trans ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hSj]
      · simp [hk]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul' (card_labels n) le_rfl).trans (le_of_eq ?_)
    have he : ENNReal.ofReal (3 * Real.exp ((n : ℝ) + 4)) *
        ENNReal.ofReal (Real.exp (-((n : ℝ) + 4))) = ENNReal.ofReal 3 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
    rw [hB, ← mul_assoc, he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h1).trans ?_)
  rw [ENNReal.tsum_mul_left, hSn, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (tsum_nonneg (bandTerm_nonneg m)))]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

lemma modelRatio_eq (γ θ : ℝ) (h : PlaneField) (n : ℕ) (x : ℝ) :
    modelRatio γ θ h n x = residual γ θ h n x * ENNReal.ofReal
      (Real.exp (-deficit θ * (X h n x + (LQGMetric.Q γ - 2) * ((n : ℝ) + 4)))) := by
  rw [S06.residual, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rw [show ∀ a b : ℝ, a * b + -a * b = 0 by intros; ring]
  simp

lemma two_le_Q {γ : ℝ} (h0 : 0 < γ) : 2 ≤ LQGMetric.Q γ := by
  have : LQGMetric.Q γ - 2 = (γ - 2) ^ 2 / (2 * γ) := by unfold LQGMetric.Q; field_simp; ring
  have : 0 ≤ (γ - 2) ^ 2 / (2 * γ) := by positivity
  linarith

lemma modelRatio_le {γ θ : ℝ} (h0 : 0 < γ) (hd : 0 < deficit θ) (h : PlaneField) (n : ℕ) (x : ℝ) :
    modelRatio γ θ h n x ≤ residual γ θ h n x *
      ENNReal.ofReal (Real.exp (-deficit θ * X h n x)) := by
  rw [modelRatio_eq]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have : 0 ≤ deficit θ * ((LQGMetric.Q γ - 2) * ((n : ℝ) + 4)) :=
    mul_nonneg hd.le (mul_nonneg (by linarith [two_le_Q h0]) (by positivity))
  linarith

/-- The deterministic chain step: from the centre back to the point. -/
lemma chain_real {d y j Xx Xz O : ℝ} (hd : 0 < d) (hj : 0 ≤ j)
    (hx : Xx ∈ Icc (-y + j) (-y + j + 1)) (hO : |Xz - Xx| ≤ O) (hO' : O ≤ j / 3) :
    d * j / 4 + -d * Xx ≤ d * (0 + 1) + d * y + -d * (Xz + y) / 3 := by
  have h1 := (abs_le.1 hO).2
  have h3 : j / 4 - Xx ≤ 1 + y - (Xz + y) / 3 := by linarith [hx.1, hx.2]
  have := mul_le_mul_of_nonneg_left h3 hd.le
  linarith [this]

end CriticalFK.P128
