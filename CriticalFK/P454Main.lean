import CriticalFK.P454Shift
import CriticalFK.P454Third
import CriticalFK.S42Statements

/-! P454: `S42.Q11_masses`, without hypotheses. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology MoT
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open S42

section
variable {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n)
  (H : ∀ a b, 0 ≤ a → 1 ≤ b → ∫⁻ p, ew a b p * n p ∂qu = ENNReal.ofReal (F a b)⁻¹)
include hn H

lemma n3_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) :
    ∫⁻ p, uw a b p * n3of n p ∂qu = ENNReal.ofReal (F a b) := by
  have m : Measurable fun p => uw a b p * n3of n p := (uw_meas _ _).mul (n3_meas hn)
  rw [← n3_exponent hn H ha hb h, qu, lintegral_prod _ m.aemeasurable]

lemma n3_symm : (fun p => n3of n p.swap) =ᵐ[qu] n3of n := by
  refine exp_uniq ((n3_meas hn).comp measurable_swap) (n3_meas hn) (Φ := F) (fun a b ha hb h => ?_)
    (fun a b ha hb h => n3_exp hn H ha hb h)
  rw [F_symm ha hb h, ← n3_exp hn H hb ha (by linarith)]
  have := lintegral_prod_swap (μ := nu) (ν := nu) (fun p => uw b a p * n3of n p)
  refine Eq.trans (lintegral_congr fun p => ?_) this
  have : uw a b p = uw b a p.swap := by unfold uw; simp only [Prod.fst_swap, Prod.snd_swap]; rw [add_comm]
  rw [this]

lemma n3_scale {t : ℝ} (ht : 0 < t) :
    (fun p : ℝ × ℝ => n3of n (t * p.1, t * p.2)) =ᵐ[qu] fun p => ENNReal.ofReal (t ^ (-5 / 2 : ℝ)) * n3of n p := by
  have hs : 0 < t ^ (-5 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  refine exp_uniq ((n3_meas hn).comp (by fun_prop)) ((n3_meas hn).const_mul _) (Φ := fun a b => t ^ (-5 / 2 : ℝ) * F a b)
    (fun a b ha hb h => ?_) (fun a b ha hb h => ?_)
  · have h1 := n3_exp hn H (a := a / t) (b := b / t) (by positivity) (by positivity) (by rw [← add_div]; positivity)
    have m : Measurable fun p => uw (a / t) (b / t) p * n3of n p := (uw_meas _ _).mul (n3_meas hn)
    rw [dens_scale ht m] at h1
    have e (p : ℝ × ℝ) : uw (a / t) (b / t) (t * p.1, t * p.2) = uw a b p := by
      unfold uw; congr 4; field_simp
    simp only [e] at h1
    have h0 : ENNReal.ofReal (t ^ 2) ≠ 0 := by simpa using ht.ne'
    refine (ENNReal.mul_right_inj h0 ENNReal.ofReal_ne_top).1 (h1.trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), F_div ht ha hb h, ← mul_assoc, ← mul_assoc]
    congr 1
    have : t ^ 2 * t ^ (-5 / 2 : ℝ) * √t = 1 := by
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num
    rw [this, one_mul]
  · have e (p : ℝ × ℝ) : uw a b p * (ENNReal.ofReal (t ^ (-5 / 2 : ℝ)) * n3of n p) =
        ENNReal.ofReal (t ^ (-5 / 2 : ℝ)) * (uw a b p * n3of n p) := by ring
    have m : Measurable fun p => uw a b p * n3of n p := (uw_meas _ _).mul (n3_meas hn)
    simp only [e]
    rw [lintegral_const_mul _ m, n3_exp hn H ha hb h, ENNReal.ofReal_mul hs.le]

lemma n1_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) :
    ∫⁻ s, ∫⁻ y, ew a b (s, y) * n (s, y) ∂nu ∂nu = ENNReal.ofReal (F a b)⁻¹ := by
  have m : Measurable fun p => ew a b p * n p := (ew_meas _ _).mul hn
  rw [← lap_all hn H ha hb h, qu, lintegral_prod _ m.aemeasurable]

theorem masses : Masses (fun a b => n (a, b)) (fun a b => n3of n (a, b)) Real.pi⁻¹ where
  meas1 := hn
  meas3 := n3_meas hn
  symm := by have := n3_symm hn H; rw [qu_eq] at this; exact this
  scale t ht := by have := n3_scale hn H ht; rw [qu_eq] at this; exact this
  exponent a b ha hb h := ⟨F a b, F_pos _ _, n3_exponent hn H ha hb h, n1_exp hn H ha hb h⟩
  pos := by positivity
  second := ae_of_all _ fun p => rfl

end

/-- **`S42.Q11_masses`**, no hypotheses. -/
theorem Q11_masses_of : CriticalFK.S42.Q11_masses := by
  obtain ⟨M, n, hM, hQ, hac, hL, hn, key, H⟩ := exists_n
  exact ⟨_, _, ⟨_, masses hn H⟩, fun μ hμ => harmonic hμ hQ hac hL hn key⟩

end CriticalFK.P454
