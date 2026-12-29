import CriticalFK.P390Moments

/-! P390: choice of the constants of the tilt, in the order of U10.6-tilt. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

/-- Real exponential moment of one row. -/
def Zr (Q : ℕ → ℕ → ℝ≥0∞) (t : ℝ) (p : ℕ) : ℝ :=
  ∑' q : ℕ+, (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p))

def Nr (Q : ℕ → ℕ → ℝ≥0∞) (t : ℝ) (p : ℕ) : ℝ :=
  ∑' q : ℕ+, (Q p q).toReal *
    (Real.log ((q : ℝ) / p) ^ 1 * Real.exp (t * Real.log ((q : ℝ) / p)))

theorem row_ne_top {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) (p : ℕ) (q : ℕ+) :
    Q p q ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum q).trans (hQ p))

theorem exp_moment_real {Q : ℕ → ℕ → ℝ≥0∞} {p : ℕ} {α C : ℝ}
    (hC : 0 ≤ C) (h : expMoment Q p α ≤ ENNReal.ofReal C) :
    (Summable fun q : ℕ+ => (Q p q).toReal * Real.exp (α * |Real.log ((q : ℝ) / p)|)) ∧
    ∑' q : ℕ+, (Q p q).toReal * Real.exp (α * |Real.log ((q : ℝ) / p)|) ≤ C := by
  have hfin : expMoment Q p α ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have ht : ∀ q : ℕ+, (Q p q).toReal * Real.exp (α * |Real.log ((q : ℝ) / p)|) =
      (Q p q * ENNReal.ofReal (Real.exp (α * |Real.log ((q : ℝ) / p)|))).toReal := by
    intro q; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [ht]
  refine ⟨ENNReal.summable_toReal hfin, ?_⟩
  rw [← ENNReal.tsum_toReal_eq fun q => ENNReal.ne_top_of_tsum_ne_top hfin q]
  exact ENNReal.toReal_le_of_le_ofReal hC h

theorem constants {Q : ℕ → ℕ → ℝ≥0∞} (hQ : LogKernelContract Q) :
    ∃ θ₀ c₀ B : ℝ, 0 < θ₀ ∧ 0 < c₀ ∧ 0 < B ∧ ∀ θ ∈ Ioo 0 θ₀, ∃ p₀ : ℕ, ∃ lam r d : ℝ,
      1 ≤ p₀ ∧ 0 < lam ∧ r < 1 ∧ 0 < d ∧ ∀ p ≥ p₀,
        (∀ t : ℝ, |t| ≤ 2 * θ → Summable fun q : ℕ+ =>
          (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p))) ∧ |θ - lam| ≤ 2 * θ ∧
        1 + 2 * d ≤ Zr Q θ p ∧ Zr Q (2 * θ) p ≤ B ∧ c₀ * θ * Zr Q θ p ≤ Nr Q θ p ∧
        Zr Q (θ - lam) p ≤ r * Zr Q θ p := by
  obtain ⟨-, -, hM0, hM1, α, c, C, hα, hc, hcC, hev⟩ := hQ
  have hC0 : 0 < C := hc.trans_le hcC
  set D : ℝ := 6 * (2 / α) ^ 3 with hD
  set D2 : ℝ := 2 * (2 / α) ^ 2 with hD2
  have hDp : 0 < D := by positivity
  have hD2p : 0 < D2 := by positivity
  refine ⟨min (α / 4) (c / (8 * D * C)), c / (2 * C), C, by positivity, by positivity, hC0,
    fun θ hθ => ?_⟩
  have hθ0 : 0 < θ := hθ.1
  have hθα : θ ≤ α / 4 := (hθ.2.trans_le (min_le_left _ _)).le
  have hθD : θ * D * C ≤ c / 8 := by
    have := (hθ.2.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set lam : ℝ := min θ (c * θ / (4 * D2 * C)) with hlam
  have hl0 : 0 < lam := by positivity
  have hlθ : lam ≤ θ := min_le_left _ _
  have hlD : lam * D2 * C ≤ c * θ / 4 := by
    have : lam ≤ c * θ / (4 * D2 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have e0 : ∀ᶠ p in atTop, 1 - c * θ ^ 2 / 16 < logMoment Q p 0 :=
    hM0.eventually_const_lt (by have : 0 < c * θ ^ 2 / 16 := by positivity
                                linarith)
  have e1 : ∀ᶠ p in atTop, -(c * θ / 16) < logMoment Q p 1 :=
    hM1.eventually_const_lt (by have : 0 < c * θ / 16 := by positivity
                                linarith)
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 (e0.and (e1.and hev))
  refine ⟨max 1 p₁, lam, 1 - lam * c * θ / (4 * C), c * θ ^ 2 / 8, le_max_left _ _, hl0,
    by have : 0 < lam * c * θ / (4 * C) := by positivity
       linarith, by positivity, fun p hp => ?_⟩
  obtain ⟨h0, h1, h2, -, h3⟩ := hp₁ p ((le_max_right _ _).trans hp)
  obtain ⟨hs, hle⟩ := exp_moment_real hC0.le h3
  have ha : ∀ q : ℕ+, 0 ≤ (Q p q).toReal := fun _ => ENNReal.toReal_nonneg
  have hZ := Z_ge hα ha hs hle hθ0.le (by linarith)
  have hN := N_ge hα ha hs hle hθ0.le (by linarith)
  have hS := Z_sub hα ha hs hle hl0.le hlθ hθα
  have hZC := Z_le ha hs hle (t := θ) (by rw [abs_of_pos hθ0]; linarith)
  have h2C := Z_le ha hs hle (t := 2 * θ) (by rw [abs_of_pos (by positivity)]; linarith)
  rw [← hD] at hZ hN
  rw [← hD2] at hS
  change logMoment Q p 0 + θ * logMoment Q p 1 + θ ^ 2 / 2 * logMoment Q p 2 - θ ^ 3 * D * C ≤
    Zr Q θ p at hZ
  change logMoment Q p 1 + θ * logMoment Q p 2 - θ ^ 2 * D * C ≤ Nr Q θ p at hN
  change Zr Q (θ - lam) p ≤ Zr Q θ p - lam * Nr Q θ p + lam ^ 2 * D2 * C at hS
  change Zr Q θ p ≤ C at hZC
  have b1 : θ ^ 2 * (θ * D * C) ≤ θ ^ 2 * (c / 8) := by gcongr
  have b2 : θ * (θ * D * C) ≤ θ * (c / 8) := by gcongr
  have b3 : θ ^ 2 / 2 * c ≤ θ ^ 2 / 2 * logMoment Q p 2 := by gcongr
  have b4 : θ * c ≤ θ * logMoment Q p 2 := by gcongr
  have b5 : θ * -(c * θ / 16) ≤ θ * logMoment Q p 1 := by gcongr
  have b6 : lam * (lam * D2 * C) ≤ lam * (c * θ / 4) := by gcongr
  have hZ1 : 1 + 2 * (c * θ ^ 2 / 8) ≤ Zr Q θ p := by nlinarith
  have hN1 : c * θ / 2 ≤ Nr Q θ p := by
    have : 0 < c * θ := by positivity
    nlinarith
  have b7 : lam * (c * θ / 2) ≤ lam * Nr Q θ p := by gcongr
  refine ⟨fun t ht => sm_exp ha hs (by linarith), ?_, hZ1, h2C, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]; linarith
  · calc c / (2 * C) * θ * Zr Q θ p ≤ c / (2 * C) * θ * C := by gcongr
      _ = c * θ / 2 := by field_simp
      _ ≤ _ := hN1
  · have : lam * c * θ / (4 * C) * Zr Q θ p ≤ lam * c * θ / 4 := by
      calc _ ≤ lam * c * θ / (4 * C) * C := by gcongr
        _ = _ := by field_simp
    nlinarith

/-! Translation to the extended nonnegative numbers of the statement. -/

theorem term_ofReal {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) {p : ℕ} (hp : 0 < p)
    (t : ℝ) (q : ℕ+) : Q p q * ENNReal.ofReal (((q : ℝ) / p) ^ t) =
      ENNReal.ofReal ((Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p))) := by
  have hqR : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (row_ne_top hQ p q), mul_comm t]

theorem normalizer_eq {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) {p : ℕ} (hp : 0 < p)
    {t : ℝ} (hs : Summable fun q : ℕ+ =>
      (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p))) :
    tiltNormalizer Q t p = ENNReal.ofReal (Zr Q t p) := by
  rw [Zr, ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hs, tiltNormalizer]
  exact tsum_congr fun q => term_ofReal hQ hp t q

theorem tilted_mean {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) {p : ℕ} (hp : 0 < p)
    {t : ℝ} (hs : Summable fun q : ℕ+ =>
      (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p))) (hZ : 0 ≤ Zr Q t p) :
    logMoment (tiltedKernel Q t) p 1 = Nr Q t p / Zr Q t p := by
  rw [logMoment, Nr, ← tsum_div_const]
  refine tsum_congr fun q => ?_
  rw [tiltedKernel, ite_eq_right q.ne_zero, term_ofReal hQ hp, normalizer_eq hQ hp hs,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hZ]
  ring

theorem tilted_neg {Q : ℕ → ℕ → ℝ≥0∞} (hQ : ∀ p, ∑' q : ℕ+, Q p q ≤ 1) {p : ℕ} (hp : 0 < p)
    {t u : ℝ} (hs : Summable fun q : ℕ+ =>
      (Q p q).toReal * Real.exp (t * Real.log ((q : ℝ) / p)))
    (hs' : Summable fun q : ℕ+ =>
      (Q p q).toReal * Real.exp ((t - u) * Real.log ((q : ℝ) / p))) (hZ : 0 < Zr Q t p) :
    (∑' q : ℕ+, tiltedKernel Q t p q *
        ENNReal.ofReal (Real.exp (-u * Real.log ((q : ℝ) / p)))) =
      ENNReal.ofReal (Zr Q (t - u) p / Zr Q t p) := by
  rw [ENNReal.ofReal_div_of_pos hZ, ← normalizer_eq hQ hp hs, ← normalizer_eq hQ hp hs',
    div_eq_mul_inv, tiltNormalizer, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun q => ?_
  rw [tiltedKernel, ite_eq_right q.ne_zero, term_ofReal hQ hp, term_ofReal hQ hp, div_eq_mul_inv,
    mul_right_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 4; ring

end CriticalFK.P390
