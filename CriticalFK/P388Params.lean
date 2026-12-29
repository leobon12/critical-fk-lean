import CriticalFK.S19StatementsGeometry
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The explicit choice of the exponents, and the uniform growth of the grid. -/
noncomputable section
open Filter Set
open scoped Classical
namespace CriticalFK.P388
open S19

/-- All exponents as fractions of the gap `g = min ξ 1 - 1/4`. -/
def exps (g : ℝ) : Exponents where
  tau := 1 / 4 + g / 5
  rho := 1 / 4 + 2 * g / 5
  s := 1 / 4 + 3 * g / 5
  sigma := 1 / 4 + 4 * g / 5
  delta := g / 100
  a := 1 + g / 2000
  b := 1 + g / 1000

theorem exists_exponents (ξ : ℝ) (hξ : 1 / 4 < ξ) : ∃ e : Exponents, e.Admissible ξ ∧
    e.rho < e.s - (e.b - 1) ∧
    e.delta < e.sigma - e.rho * (1 - e.delta / 2) ∧
    (e.rho + e.b - 1) * (1 - e.delta / 2) < e.sigma ∧
    ∃ c₂ η : ℝ, 0 < c₂ ∧ 0 < η ∧
      η < e.rho - (1 - e.rho) * c₂ ∧
      1 - e.sigma - (1 - η) * (1 - e.delta) / (1 + c₂) < 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = min ξ 1 - 1 / 4 := ⟨_, rfl⟩
  have h0 : 0 < g := by
    rw [hg]; have : 1 / 4 < min ξ 1 := lt_min hξ (by norm_num)
    linarith
  have h1 : g ≤ 3 / 4 := by rw [hg]; have := min_le_right ξ 1; linarith
  have hm : min ξ 1 = 1 / 4 + g := by linarith
  refine ⟨exps g, ?_, ?_, ?_, ?_, g / 100, g / 100, by positivity, by positivity, ?_, ?_⟩
  · unfold Exponents.Admissible
    rw [hm]
    simp only [exps, lt_min_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [exps]; linarith
  · simp only [exps]; nlinarith
  · simp only [exps]; nlinarith
  · simp only [exps]; nlinarith
  · simp only [exps]
    rw [sub_neg, lt_div_iff₀ (by positivity)]
    nlinarith

/-- The exponential beats the linear term, with an explicit threshold. -/
theorem margin {δ L R : ℝ} (hd : 0 < δ) (hL0 : 0 < L) (hLR : 4 * (|R| + 1) < δ ^ 2 * L) :
    R < 2 * (Real.exp (7 / 8 * δ * L) / 3) / L := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := 7 / 8 * δ * L) (by positivity)
  have h0 : 0 ≤ 7 / 8 * δ * L := by positivity
  have h9 : (7 / 8 * δ * L) ^ 2 / 2 = 49 / 128 * (δ ^ 2 * L * L) := by ring
  have h8 : 0 ≤ δ ^ 2 * L * L := by positivity
  have h5 : R * L ≤ (|R| + 1) * L :=
    mul_le_mul_of_nonneg_right ((le_abs_self R).trans (by linarith)) hL0.le
  have h6 : 4 * (|R| + 1) * L < δ ^ 2 * L * L := mul_lt_mul_of_pos_right hLR hL0
  rw [lt_div_iff₀ hL0]
  linarith

theorem budget_ge {p : ℕ} (hlp : 0 < Real.log p) :
    2 * (p / Real.log p) ≤ (F14.segmentBudget p : ℝ) := by
  have h1 : F14.timeUnit p < ⌊F14.timeUnit p⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊F14.timeUnit p⌋₊ : ℕ) : ℝ) ≤ F14.segmentBudget p :=
    Nat.cast_le.2 (le_max_right _ _)
  have h3 : (1 : ℝ) ≤ F14.segmentBudget p := by
    exact_mod_cast (le_max_left 1 ⌊F14.timeUnit p⌋₊)
  have h4 : 4 * (p / Real.log p) ≤ F14.timeUnit p := by
    unfold F14.timeUnit
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.pi_gt_three]
  linarith

theorem width_ge {p : ℕ} {L t u : ℝ} (hp0 : (0 : ℝ) < p) (hlp : 0 < Real.log p)
    (hl' : Real.log p ≤ L) (hbN : u ≤ Real.log p + 1 - t) :
    2 * (Real.exp t / 3) / L ≤ timeWidth (F14.segmentBudget p) u := by
  have hexp : Real.exp t / 3 ≤ p * Real.exp (-u) := by
    have h1 : Real.exp (t - 1) ≤ Real.exp (Real.log p + -u) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add, Real.exp_log hp0, Real.exp_sub] at h1
    refine le_trans ?_ h1
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) ?_
    have := Real.exp_one_lt_d9; linarith
  have hT := budget_ge hlp
  unfold timeWidth
  calc 2 * (Real.exp t / 3) / L
      ≤ 2 * (p * Real.exp (-u)) / L := by
        have : 0 < L := hlp.trans_le hl'
        gcongr
    _ ≤ 2 * (p * Real.exp (-u)) / Real.log p :=
        div_le_div_of_nonneg_left (by positivity) hlp hl'
    _ = 2 * (p / Real.log p) * Real.exp (-u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le

/-- The arithmetic of the tested range, with `l = log p` and `L = log P`. -/
theorem range_arith {δ b L l k N : ℝ} (hd : 0 < δ)
    (hb1 : b - 1 < δ / 8) (hk : 0 ≤ k) (hN0 : 0 ≤ N) (hL0 : 0 < L)
    (hl : L - (k + 1) < l) (hN : k + N ≤ (1 - δ) * L) :
    N + δ * L - 1 < l ∧ b * N ≤ l + 1 - 7 / 8 * δ * L := by
  have h1 : (1 - δ) * L = L - δ * L := by ring
  have h2 : 0 < δ * L := mul_pos hd hL0
  have hNL : N ≤ L := by linarith
  have h3 : (b - 1) * N ≤ δ / 8 * L := mul_le_mul hb1.le hNL hN0 (by positivity)
  have h4 : b * N = N + (b - 1) * N := by ring
  constructor
  · linarith
  · rw [h4]; linarith

theorem grid (e : Exponents) (ξ : ℝ) (he : e.Admissible ξ) (C : ℝ) (R : ℝ) :
    ∃ P₀ > 1, ∀ P ≥ P₀, ∀ p k N, TestedRange e C P p k N →
      R < timeWidth (F14.segmentBudget p) (e.b * N) ∧
      (N : ℝ) + e.delta * Real.log P - 1 < Real.log p := by
  obtain ⟨-, -, -, -, -, hd, -, -, -, hb⟩ := he
  have hb1 : e.b - 1 < e.delta / 8 := hb.trans_le (min_le_left _ _)
  refine ⟨Real.exp (4 * (|R| + 1) / e.delta ^ 2 + 1 / e.delta),
    Real.one_lt_exp_iff.2 (by positivity), ?_⟩
  rintro P hP p k N ⟨hP1, ⟨hp0, hpk, hpk'⟩, -, hN⟩
  have hP0 : 0 < P := by linarith
  have hL : 4 * (|R| + 1) / e.delta ^ 2 + 1 / e.delta ≤ Real.log P :=
    (Real.le_log_iff_exp_le hP0).2 hP
  have hp0' : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  have hl : Real.log P - (k + 1) < Real.log p := by
    have h := Real.log_lt_log (by positivity) hpk
    rw [Real.log_mul hP0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hl' : Real.log p ≤ Real.log P := by
    refine Real.log_le_log hp0' (hpk'.trans ?_)
    exact mul_le_of_le_one_right hP0.le (Real.exp_le_one_iff.2 (by simp))
  have ha1 : 0 < 4 * (|R| + 1) / e.delta ^ 2 := by positivity
  have ha2 : 0 < 1 / e.delta := by positivity
  have hL0 : 0 < Real.log P := by linarith
  have hLδ : 1 < e.delta * Real.log P := by
    have h1 : 1 / e.delta < Real.log P := by linarith
    rw [div_lt_iff₀ hd] at h1; linarith
  have hLR : 4 * (|R| + 1) < e.delta ^ 2 * Real.log P := by
    have h1 : 4 * (|R| + 1) / e.delta ^ 2 < Real.log P := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  obtain ⟨key, hbN⟩ := range_arith hd hb1 (Nat.cast_nonneg k) hN0 hL0 hl hN
  have hlp : 0 < Real.log p := by linarith
  exact ⟨(margin hd hL0 hLR).trans_le (width_ge hp0' hlp hl' hbN), key⟩

theorem U10_8_parameters_of : CriticalFK.S19.U10_8_parameters :=
  ⟨exists_exponents, fun e ξ he C _ R => grid e ξ he C R⟩

#print axioms U10_8_parameters_of
end CriticalFK.P388
