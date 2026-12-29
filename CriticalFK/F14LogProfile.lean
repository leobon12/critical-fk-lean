import CriticalFK.F14Likelihood
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CriticalFK.F14
open Filter
open scoped Topology ENNReal

noncomputable def logProfile (x : ℝ) : ℝ :=
  8 * Real.log x / (Real.pi ^ 2 * x ^ 2)

theorem logProfile_pos {x : ℝ} (hx : 1 < x) : 0 < logProfile x := by
  unfold logProfile
  exact div_pos (mul_pos (by norm_num) (Real.log_pos hx))
    (mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (by linarith)))

theorem logProfile_eighth {p q : ℝ}
    (hp : Real.exp (2 : ℝ)⁻¹ ≤ p / 8) (hpq : p ≤ 8 * q) :
    logProfile q ≤ 64 * logProfile p := by
  have hpp : 0 < p := by have := Real.exp_pos (2 : ℝ)⁻¹; linarith
  have he : p / 8 ≤ q := by linarith
  have hmono := Real.log_div_self_rpow_antitoneOn (a := (2 : ℝ)) (by norm_num)
    hp (hp.trans he) he
  simp only [Real.rpow_two] at hmono
  have hfirst : logProfile q ≤ logProfile (p / 8) := by
    calc
      logProfile q = (8 / Real.pi ^ 2) * (Real.log q / q ^ 2) := by
        unfold logProfile; ring
      _ ≤ (8 / Real.pi ^ 2) * (Real.log (p / 8) / (p / 8) ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = logProfile (p / 8) := by unfold logProfile; ring
  have hl : Real.log (p / 8) ≤ Real.log p :=
    Real.log_le_log (by positivity) (by linarith)
  apply hfirst.trans
  calc
    logProfile (p / 8) = (64 * 8 / (Real.pi ^ 2 * p ^ 2)) * Real.log (p / 8) := by
      unfold logProfile; ring
    _ ≤ (64 * 8 / (Real.pi ^ 2 * p ^ 2)) * Real.log p :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 64 * logProfile p := by unfold logProfile; ring

theorem logProfile_ratio_bound (f : ℕ → ℝ)
    (ha : Tendsto (fun p : ℕ => f p / logProfile p) atTop (𝓝 1)) :
    ∃ p₀ : ℕ, 8 ≤ p₀ ∧ ∀ p ≥ p₀, ∀ q : ℕ,
      p ≤ 8 * q → f q / f p ≤ 256 := by
  have he : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < f n / logProfile n ∧
      f n / logProfile n < 2 :=
    ha.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let M := max (max N 2) ⌈Real.exp (2 : ℝ)⁻¹⌉₊
  refine ⟨8 * M, by dsimp [M]; omega, ?_⟩
  intro p hp q hpq
  have hMp : M ≤ p := by omega
  have hMq : M ≤ q := by omega
  have hM2 : 2 ≤ M := by dsimp [M]; omega
  have hMN : N ≤ M := by dsimp [M]; omega
  have h2p : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h2q : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hpp := logProfile_pos h2p
  have hqq := logProfile_pos h2q
  have hpl : logProfile p / 2 ≤ f p := by
    have h := (lt_div_iff₀ hpp).mp (hN p (by omega)).1
    linarith
  have hqu : f q ≤ 2 * logProfile q :=
    ((div_lt_iff₀ hqq).mp (hN q (by omega)).2).le
  have hfp : 0 < f p := by linarith
  have hexp : Real.exp (2 : ℝ)⁻¹ ≤ (M : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (max N 2) _))
  have hp' : (8 : ℝ) * M ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) ≤ 8 * q := by exact_mod_cast hpq
  have hprof : logProfile q ≤ 64 * logProfile p :=
    logProfile_eighth (by linarith) hpq'
  apply (div_le_iff₀ hfp).mpr
  nlinarith

/-- P26 supplies the two partition inputs; the stopped-law reduction is proved here. -/
theorem stopped_word_domination_of_partition
    (hf : ∀ p, partition p < ⊤)
    (ha : Tendsto (fun p : ℕ => criticalF p /
      (8 * Real.log p / (Real.pi ^ 2 * (p : ℝ) ^ 2))) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, 8 ≤ p₀ ∧ ∀ p ≥ p₀, ∀ w : Word,
      segmentWordMass p w ≤ ENNReal.ofReal (C * rawWeight markedRawWeight w) := by
  obtain ⟨p₀, hp₀, hb⟩ := logProfile_ratio_bound criticalF ha
  refine ⟨256, by norm_num, p₀, hp₀, ?_⟩
  intro p hp w
  exact stopped_word_bound_of_ratio hf p (by omega) w 256 (hb p hp) (by omega)

end CriticalFK.F14
