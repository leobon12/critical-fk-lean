import CriticalFK.P128Tilt
import CriticalFK.S06StatementsBoundary
import CriticalFK.S04Statements3

/-! P128. One centre, one scale, one deficit band (U4.10-grid, p.50): ballot estimate under the
endpoint tilt, moments of the residual, oscillation tail, and the undone tilt. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04 CriticalFK.S06

lemma xi0_pos : 0 < xi0 := gamma0_spec.2.2.1
lemma deficit_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : 0 < deficit θ :=
  mul_pos (by linarith [hθ.2]) xi0_pos

/-- The bad event at one centre in one band. -/
def bandBad (γ θ y : ℝ) (n : ℕ) (x : ℝ) (j : ℕ) : Set PlaneField :=
  {h | h ∈ barrier y ∧ X h n x ∈ Icc (-y + j) (-y + j + 1) ∧
    (ENNReal.ofReal (Real.exp (deficit θ * j / 4)) < residual γ θ h n x ∨
      (j : ℝ) / 3 < oscillation 10 (n + 4) x h)}

/-- The deterministic part of the bound at one scale. -/
def scaleTerm (m n : ℕ) : ℝ :=
  (1 + Real.log (2 + ((n + 4 : ℕ) : ℝ))) ^ m * ((n + 4 : ℕ) : ℝ) ^ (-(5/4 : ℝ))
def bandTerm (m j : ℕ) : ℝ := (1 + (j : ℝ)) ^ m * Real.exp (-(j : ℝ))

lemma scaleTerm_nonneg (m n : ℕ) : 0 ≤ scaleTerm m n := by
  have : 0 ≤ Real.log (2 + ((n + 4 : ℕ) : ℝ)) :=
    Real.log_nonneg (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
  unfold scaleTerm; positivity
lemma bandTerm_nonneg (m j : ℕ) : 0 ≤ bandTerm m j := by unfold bandTerm; positivity

/-- Tail of the two tests at one centre, faster than any fixed exponential in `j`. -/
lemma tests_tail {R : PlaneField → ℝ≥0∞} {O : PlaneField → ℝ} {Q : Measure PlaneField}
    {d C₁ C₂ c : ℝ} (hd : 0 < d) (hc : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hR : AEMeasurable R Q) (hm : moment Q R (48 / d) ≤ ENNReal.ofReal C₁) (j : ℕ)
    (hO : Q {h | (j : ℝ) / 3 < O h} ≤ ENNReal.ofReal (C₂ * Real.exp (-c * ((j : ℝ) / 3) ^ 2))) :
    Q ({h | ENNReal.ofReal (Real.exp (d * j / 4)) < R h} ∪ {h | (j : ℝ) / 3 < O h}) ≤
      ENNReal.ofReal ((C₁ + C₂ * Real.exp (324 / c)) * Real.exp (-12 * j)) := by
  have hp : 0 < 48 / d := by positivity
  have h1 : Q {h | ENNReal.ofReal (Real.exp (d * j / 4)) < R h} ≤
      ENNReal.ofReal (C₁ * Real.exp (-12 * j)) := by
    have hsub : {h | ENNReal.ofReal (Real.exp (d * j / 4)) < R h} ⊆
        {h | ENNReal.ofReal (Real.exp (12 * j)) ≤ R h ^ (48 / d)} := fun h hh => by
      have := ENNReal.rpow_le_rpow (le_of_lt hh) hp.le
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        show d * j / 4 * (48 / d) = 12 * (j : ℝ) by field_simp; ring] at this
      exact this
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (hR.pow_const _)
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    exact ENNReal.div_le_div_right hm _
  have h2 : C₂ * Real.exp (-c * ((j : ℝ) / 3) ^ 2) ≤
      C₂ * Real.exp (324 / c) * Real.exp (-12 * j) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le
    have : 0 ≤ (c * j / 3 - 18) ^ 2 / c := by positivity
    have e : (c * j / 3 - 18) ^ 2 / c = c * ((j : ℝ) / 3) ^ 2 - 12 * j + 324 / c := by
      field_simp; ring
    linarith
  refine (measure_union_le _ _).trans ((add_le_add h1
    (hO.trans (ENNReal.ofReal_le_ofReal h2))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

/-- **One centre and one band**, with the count `exp(n+4)` of the centres already gained. -/
lemma band_bound {γ θ : ℝ} {C₀ K : ℝ} (hC₀ : 0 < C₀) (hK : 0 < K) {m : ℕ}
    (hbal : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ enlargedInterval, ∀ y : ℝ, 0 ≤ y → ∀ j : ℤ,
      (gaussianTilt 1 n x) (P06.ballotEvent
          (fun i h => 2 * (i : ℝ) - semicircleAverage h i x) n y j)
        ≤ ENNReal.ofReal (C₀ * (1+y+|(j:ℝ)|+Real.log (2+(n:ℝ))) ^ m * (n:ℝ) ^ (-(3/2:ℝ))))
    {n : ℕ} {x : ℝ} (hx : x ∈ enlargedInterval) (j : ℕ)
    (htest : (gaussianTilt 1 (n + 4 : ℕ) x)
      ({h | ENNReal.ofReal (Real.exp (deficit θ * j / 4)) < residual γ θ h n x} ∪
        {h | (j : ℝ) / 3 < oscillation 10 (n + 4) x h}) ≤
          ENNReal.ofReal (K * Real.exp (-12 * j)))
    {y : ℝ} (hy : 1 ≤ y) :
    pinnedLaw (bandBad γ θ y n x j) ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) + 4))) *
      (ENNReal.ofReal (4 * Real.exp 1 * C₀ ^ (5/6 : ℝ) * K ^ (1/6 : ℝ) *
        (1 + y) ^ m * Real.exp (-y)) *
        (ENNReal.ofReal (scaleTerm m n) * ENNReal.ofReal (bandTerm m j))) := by
  set N : ℕ := n + 4 with hN
  have hNr : (N : ℝ) = (n : ℝ) + 4 := by rw [hN]; push_cast; ring
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
  have hL : 0 ≤ Real.log (2 + (N : ℝ)) := Real.log_nonneg (by linarith)
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  -- the endpoint band undoes the tilt
  have h1 := undo_tilt N hx (E := bandBad γ θ y n x j) (u := y - j - 1) fun h hh => by
    have := hh.2.1.2
    simp only [X, ← hNr] at this
    linarith
  -- survival and band; tests
  have hB : bandBad γ θ y n x j ⊆ P06.ballotEvent
      (fun i h => 2 * (i : ℝ) - semicircleAverage h i x) N y ((j : ℤ) : ℝ) := fun h hh => by
    refine ⟨?_, fun i hi _ => ?_⟩
    · have := hh.2.1
      simp only [X, ← hNr] at this
      simpa using this
    · have := hh.1 i hi x hx
      linarith
  have h2 := two_events (Q := gaussianTilt 1 (N : ℕ) x) hB
    (show bandBad γ θ y n x j ⊆ _ from fun h hh => hh.2.2)
  have h3 := hbal N hN1 x hx y (by linarith) j
  rw [Int.cast_natCast, abs_of_nonneg hj] at h3
  set S : ℝ := 1 + y + j + Real.log (2 + (N : ℝ)) with hS
  have hS1 : 1 ≤ S := by linarith
  have h4 : (gaussianTilt 1 (N : ℕ) x) (bandBad γ θ y n x j) ≤
      ENNReal.ofReal (C₀ ^ (5/6 : ℝ) * K ^ (1/6 : ℝ) *
        (S ^ m * (N : ℝ) ^ (-(5/4 : ℝ)) * Real.exp (-2 * j))) := by
    refine h2.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h3 (by norm_num))
      (ENNReal.rpow_le_rpow htest (by norm_num))).trans ?_)
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₀.le (by positivity),
      Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.rpow_mul hN0.le, ← Real.exp_mul,
      show -(3/2 : ℝ) * (5/6) = -(5/4) by norm_num,
      show -12 * (j : ℝ) * (1/6) = -2 * j by ring]
    have : (S ^ m) ^ (5/6 : ℝ) ≤ S ^ m :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hS1) (by norm_num)).trans
        (Real.rpow_one _).le
    calc C₀ ^ (5/6 : ℝ) * (S ^ m) ^ (5/6 : ℝ) * (N : ℝ) ^ (-(5/4 : ℝ)) *
          (K ^ (1/6 : ℝ) * Real.exp (-2 * j))
        ≤ C₀ ^ (5/6 : ℝ) * S ^ m * (N : ℝ) ^ (-(5/4 : ℝ)) *
          (K ^ (1/6 : ℝ) * Real.exp (-2 * j)) := by gcongr
      _ = _ := by ring
  have h5 : S ≤ (1 + y) * (1 + j) * (1 + Real.log (2 + (N : ℝ))) := by
    have a : 0 ≤ y := by linarith
    have e : (1 + y) * (1 + j) * (1 + Real.log (2 + (N : ℝ))) - S =
      y * j + (y + j + y * j) * Real.log (2 + (N : ℝ)) := by rw [hS]; ring
    have : 0 ≤ y * j + (y + j + y * j) * Real.log (2 + (N : ℝ)) := by positivity
    linarith
  refine h1.trans ((mul_le_mul' le_rfl h4).trans ?_)
  rw [← ENNReal.ofReal_mul (scaleTerm_nonneg m n), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-(N : ℝ) - (y - j - 1)) * Real.exp (-2 * j) =
      Real.exp (-((n : ℝ) + 4)) * Real.exp 1 * Real.exp (-y) * Real.exp (-(j : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hNr]
    congr 1; ring
  calc 4 * Real.exp (-(N : ℝ) - (y - j - 1)) * (C₀ ^ (5/6 : ℝ) * K ^ (1/6 : ℝ) *
        (S ^ m * (N : ℝ) ^ (-(5/4 : ℝ)) * Real.exp (-2 * j)))
      = 4 * C₀ ^ (5/6 : ℝ) * K ^ (1/6 : ℝ) * S ^ m * (N : ℝ) ^ (-(5/4 : ℝ)) *
        (Real.exp (-(N : ℝ) - (y - j - 1)) * Real.exp (-2 * j)) := by ring
    _ ≤ 4 * C₀ ^ (5/6 : ℝ) * K ^ (1/6 : ℝ) *
        ((1 + y) * (1 + j) * (1 + Real.log (2 + (N : ℝ)))) ^ m * (N : ℝ) ^ (-(5/4 : ℝ)) *
        (Real.exp (-(N : ℝ) - (y - j - 1)) * Real.exp (-2 * j)) := by gcongr
    _ = _ := by rw [hexp, mul_pow, mul_pow]; simp only [scaleTerm, bandTerm]; ring

end CriticalFK.P128
