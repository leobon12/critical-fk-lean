import CriticalFK.P1302Normal

/-! P1302: uniform integrability of the normalizer of the nuisance stage. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

variable {c : FiniteChartCode}

/-- Where N is above twice the bound M of its first part, it is at most twice its second part. -/
theorem tail_of_split {A : Type*} [MeasurableSpace A] (Q : Measure A) (N N₂ : A → ℝ≥0∞) {M : ℝ≥0∞}
    (hM : M ≠ ∞) (h : ∀ a, N a ≤ M + N₂ a) (hm : MeasurableSet {a | 2 * M < N a}) :
    ∫⁻ a in {a | 2 * M < N a}, N a ∂Q ≤ 2 * ∫⁻ a, N₂ a ∂Q := by
  calc _ ≤ ∫⁻ a in {a | 2 * M < N a}, 2 * N₂ a ∂Q := by
        refine setLIntegral_mono' hm fun a ha => ?_
        have h1 : M ≤ N₂ a := by
          by_contra hn
          have : N a ≤ M + M := (h a).trans (by gcongr; exact (not_le.1 hn).le)
          rw [← two_mul] at this
          exact absurd ha (not_lt.2 this)
        exact (h a).trans (by rw [two_mul]; gcongr)
    _ ≤ ∫⁻ a, 2 * N₂ a ∂Q := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ (by norm_num)

theorem long_order (c : FiniteChartCode) (hr : ∑ b, blockRank c b ≤ c.firsts) {P B : ℝ}
    (hP : 1 < P) (hB : 0 < B) :
    ENNReal.ofReal (8 * Real.sqrt P) ^ freeChunks c *
      (ENNReal.ofReal (8 * P) ^ (c.firsts - ∑ b, blockRank c b) *
        (ENNReal.ofReal (10 * F05.peelingTime P) * ENNReal.ofReal (B / P ^ 2)) ^ freeSweeps c) =
      ENNReal.ofReal (8 ^ freeChunks c * 8 ^ (c.firsts - ∑ b, blockRank c b) *
        (10 * B) ^ freeSweeps c * nuisanceScale c P) := by
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  have hs := Real.sqrt_pos.2 hP0
  obtain ⟨k, hk⟩ : ∃ k, c.firsts = ∑ b, blockRank c b + k := ⟨c.firsts - ∑ b, blockRank c b, by omega⟩
  have hk' : c.firsts - ∑ b, blockRank c b = k := by omega
  have hz : (c.firsts : ℤ) - (∑ b, (blockRank c b : ℤ)) - 2 * freeSweeps c =
      (k : ℤ) - (2 * freeSweeps c : ℕ) := by
    have : (c.firsts : ℤ) = ∑ b, (blockRank c b : ℤ) + k := by rw [hk]; push_cast; ring
    rw [this]; push_cast; ring
  rw [hk', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [nuisanceScale, hz, zpow_sub₀ hP0.ne', zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
    mul_pow, mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul]
  ring

theorem short_order {x : PalmSample} {P₀ : ℝ} {m : MosaicMarks} (hc : c.Separable)
    (hx : c.Realized x P₀ m) (hs : c.key.schema.sweeps ≠ 0)
    (hle : 2 * c.key.schema.sweeps ≤ c.firsts) {C η P : ℝ} (hC : 0 < C) (hη : 0 ≤ η) (hP : 1 < P) :
    ENNReal.ofReal (8 * Real.sqrt P) ^ freeChunks c *
        (ENNReal.ofReal C * (∏ b, ENNReal.ofReal (blockScale c b P)) *
        (ENNReal.ofReal (8 * P) ^ (c.firsts - 2 * c.key.schema.sweeps) *
          (ENNReal.ofReal (η * F05.peelingTime P) *
            ENNReal.ofReal (10 * F05.peelingTime P) ^ (c.key.schema.sweeps - 1)))) =
      ENNReal.ofReal (η * (8 ^ freeChunks c * C * 8 ^ (c.firsts - 2 * c.key.schema.sweeps) *
        10 ^ (c.key.schema.sweeps - 1)) * nuisanceScale c P) := by
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  have hq := Real.sqrt_pos.2 hP0
  have hE := envScale_pos c hP
  have hN := nuisanceScale_pos c hP
  rw [← ENNReal.ofReal_prod_of_nonneg fun b _ => (blockScale_pos c b hP).le,
    ← scale_split hP (sweeps_split hc hx), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hs
  obtain ⟨k, hk⟩ : ∃ k, c.firsts = 2 * c.key.schema.sweeps + k := ⟨_, (Nat.add_sub_of_le hle).symm⟩
  have hk' : c.firsts - 2 * c.key.schema.sweeps = k := by omega
  have hn' : c.key.schema.sweeps - 1 = n := by omega
  have he : envScale c P * (Real.sqrt P ^ freeChunks c * P ^ k * F05.peelingTime P ^ (n+1)) = 1 := by
    have h1 : (2 * (c.key.schema.sweeps : ℤ) - c.firsts) = -(k : ℤ) := by
      rw [hk]; push_cast; ring
    rw [envScale, h1, hn, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
    have := hT.ne'
    field_simp
  rw [hk', hn', mul_pow, mul_pow, mul_pow]
  linear_combination (η * (8 ^ freeChunks c * C * 8 ^ k * 10 ^ n) * nuisanceScale c P) * he

/-- UNIFORM INTEGRABILITY OF THE NUISANCE NORMALIZER, in units of `nuisanceScale`. -/
theorem normalizer_tail (c : FiniteChartCode) (hc : c.Separable) (ε : ℝ) (hε : 0 < ε) :
    ∃ r P₀ : ℝ, 0 ≤ r ∧ ∀ P ≥ P₀,
      ∫⁻ a in {a | ENNReal.ofReal (r * nuisanceScale c P) < nuisanceTotal c P a},
        nuisanceTotal c P a / ENNReal.ofReal (nuisanceScale c P)
          ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤ ENNReal.ofReal ε := by
  obtain ⟨x, P₁, m, hx⟩ := P552.compilable_realized c hc.1
  have hle := (ends_total hx le_rfl fun _ _ => 0).1
  have hrank : ∑ b, blockRank c b ≤ c.firsts := (Nat.le_add_left _ _).trans (kernel_order hc)
  obtain ⟨C, hC, hjoint⟩ := fibre_joint hc
  set M' := 8 ^ freeChunks c * C * 8 ^ (c.firsts - 2 * c.key.schema.sweeps) *
        10 ^ (c.key.schema.sweeps - 1) with hM'
  have hM'0 : 0 < M' := by positivity
  set s := c.key.schema.sweeps with hsdef
  set η := ε / (2 * (s * M') + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨B, P₂, hB0, hB⟩ := long_steps hη0
  set M := 8 ^ freeChunks c * 8 ^ (c.firsts - ∑ b, blockRank c b) * (10 * B) ^ freeSweeps c with hM
  have hM0 : 0 < M := by positivity
  refine ⟨2 * M, max P₂ 2, by positivity, fun P hP => ?_⟩
  have hP1 : 1 < P := by have := (le_max_right _ _).trans hP; linarith
  have hN := nuisanceScale_pos c hP1
  set S := ENNReal.ofReal (nuisanceScale c P) with hS
  have hS0 : S ≠ 0 := (ENNReal.ofReal_pos.2 hN).ne'
  have hSt : S ≠ ∞ := ENNReal.ofReal_ne_top
  set Q := Measure.pi fun b => referenceBlockLaw c b P
  have h1 : ∀ a, nuisanceTotal c P a ≤ ENNReal.ofReal (M * nuisanceScale c P) +
      shortTotal c η P a := by
    intro a
    refine (total_split hP1 (hB P ((le_max_left _ _).trans hP) hP1) a).trans ?_
    gcongr
    exact (long_total hc hP1.le _ a).trans (le_of_eq (long_order c hrank hP1 hB0))
  have hset : {a | ENNReal.ofReal (2 * M * nuisanceScale c P) < nuisanceTotal c P a} =
      {a | 2 * ENNReal.ofReal (M * nuisanceScale c P) < nuisanceTotal c P a} := by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; simp
  have h2 := tail_of_split Q (nuisanceTotal c P) (shortTotal c η P) ENNReal.ofReal_ne_top h1
    (to_countable _).measurableSet
  have h3 : ∫⁻ a, shortTotal c η P a ∂Q ≤ ENNReal.ofReal (s * (η * M')) * S := by
    refine (short_mean hc hη0.le hP1 (hjoint P hP1)).trans ?_
    by_cases hs : c.key.schema.sweeps = 0
    · simp [hs]
    · rw [short_order hc hx hs hle hC hη0.le hP1, hS, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  rw [hset]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hS0)]
  calc _ ≤ 2 * (ENNReal.ofReal (s * (η * M')) * S) * S⁻¹ := by gcongr; exact h2.trans (by gcongr)
    _ = ENNReal.ofReal (2 * (s * (η * M'))) := by
        rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hS0 hSt, mul_one,
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hη]
        have : 2 * (s * (ε / (2 * (s * M') + 1) * M')) = ε * ((2 * (s * M')) / (2 * (s * M') + 1)) := by
          field_simp
        rw [this]
        refine mul_le_of_le_one_right hε.le ?_
        rw [div_le_one (by positivity)]
        linarith

#print axioms normalizer_tail
end CriticalFK.P1302
