import CriticalFK.S03StatementsRings
import CriticalFK.S03Witnesses
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! Mass, geometric-summand law and moderate deviations of the ring kernel. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03

theorem ringKernel_nonneg (k l : ℕ) : 0 ≤ ringKernel k l := by
  unfold ringKernel; positivity

theorem prod_geometric {k : ℕ} (u : Fin (k+1) → ℕ) :
    ∏ i, geometricMass (u i) = (1/2 : ℝ≥0∞) ^ ((∑ i, u i) + (k+1)) := by
  simp only [geometricMass, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  simp

theorem card_tuples (k l : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin (k+1))) l).card = Nat.choose (k+l) k := by
  have h : (Finset.piAntidiag (Finset.univ : Finset (Fin (k+1))) l).card =
      (Finset.finsuppAntidiag (Finset.univ : Finset (Fin (k+1))) l).card := by
    refine Finset.card_equiv Finsupp.equivFunOnFinite.symm fun u => ?_
    simp [Finset.mem_piAntidiag, Finset.mem_finsuppAntidiag]
  rw [h, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show k + 1 + l - 1 = k + l by omega, Nat.choose_symm_add]

theorem geometric_law (k l : ℕ) : ENNReal.ofReal (ringKernel k l/2) =
    ∑' u : Fin (k+1) → ℕ, if (∑ i, u i) = l then ∏ i, geometricMass (u i) else 0 := by
  have h1 : ∀ u : Fin (k+1) → ℕ, (if (∑ i, u i) = l then ∏ i, geometricMass (u i) else 0) =
      if u ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k+1))) l
        then (1/2 : ℝ≥0∞)^(l+(k+1)) else 0 := by
    intro u
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    split_ifs with h
    · rw [prod_geometric, h]
    · rfl
  simp_rw [h1]
  rw [tsum_eq_sum (s := Finset.piAntidiag (Finset.univ : Finset (Fin (k+1))) l)
    (fun u hu => ite_eq_right hu), Finset.sum_congr rfl (fun u hu => ite_eq_left hu),
    Finset.sum_const, card_tuples, nsmul_eq_mul]
  have : ringKernel k l/2 = (Nat.choose (k+l) k : ℝ) * (1/2)^(l+(k+1)) := by
    unfold ringKernel; ring
  rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)]
  congr 3
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- Exponential moment of the ring kernel. -/
theorem hasSum_exp (k : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h2 : r < 2) :
    HasSum (fun l => ringKernel k l * r^l) ((1/2)^k / (1-r/2)^(k+1)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k (r := r/2)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)).mul_left ((1/2:ℝ)^k)
  have e : (fun l => ringKernel k l * r^l) =
      fun i => (1/2:ℝ)^k * (((i+k).choose k : ℝ) * (r/2)^i) := by
    funext l
    unfold ringKernel
    rw [Nat.add_comm k l, pow_add, div_pow r, one_div_pow 2 l]
    ring
  rw [e]
  rwa [mul_one_div] at h

theorem exp_quad {t : ℝ} (h1 : -(1/8) ≤ t) (h2 : t ≤ 1/8) :
    exp (-(t + 3*t^2)) ≤ 2 - exp t := by
  have a := Real.abs_exp_sub_one_sub_id_le (x := t) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hy : |-(t+3*t^2)| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have b := Real.abs_exp_sub_one_sub_id_le hy
  have a' := (abs_le.mp a).2
  have b' := (abs_le.mp b).2
  have : (1+3*t)^2 ≤ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr this)]

/-- Centred exponential moment. -/
theorem centred_moment (k : ℕ) {t : ℝ} (h1 : -(1/8) ≤ t) (h2 : t ≤ 1/8) :
    ∃ S : ℝ, HasSum (fun l : ℕ => ringKernel k l * exp (t*((l:ℝ)-k))) S ∧
      S ≤ 2 * exp (t + 3*t^2*(k+1)) := by
  have hq := exp_quad h1 h2
  have hpos : 0 < 2 - exp t := lt_of_lt_of_le (exp_pos _) hq
  have h := (hasSum_exp k (exp_pos t).le (by linarith)).mul_left (exp (-(t*k)))
  refine ⟨exp (-(t*k)) * ((1/2)^k / (1-exp t/2)^(k+1)), ?_, ?_⟩
  · have e : (fun l : ℕ => ringKernel k l * exp (t*((l:ℝ)-k))) =
        fun l => exp (-(t*k)) * (ringKernel k l * exp t^l) := by
      funext l
      rw [← exp_nat_mul, show t*((l:ℝ)-k) = -(t*k) + l*t by ring, exp_add]
      ring
    rw [e]; exact h
  · have e : (1/2:ℝ)^k / (1-exp t/2)^(k+1) = 2/(2-exp t)^(k+1) := by
      rw [show 1 - exp t/2 = (1/2)*(2-exp t) by ring, mul_pow]
      field_simp
      rw [pow_succ]; ring
    rw [e]
    have h3 : exp (-((k+1:ℕ)*(t+3*t^2))) ≤ (2-exp t)^(k+1) := by
      have := pow_le_pow_left₀ (exp_pos _).le hq (k+1)
      rw [← exp_nat_mul, mul_neg] at this
      exact this
    calc exp (-(t*k)) * (2/(2-exp t)^(k+1))
        ≤ exp (-(t*k)) * (2/exp (-((k+1:ℕ)*(t+3*t^2)))) := by gcongr
      _ = 2 * exp (t + 3*t^2*(k+1)) := by
          rw [exp_neg ((k+1:ℕ)*(t+3*t^2)), div_inv_eq_mul, mul_left_comm, ← exp_add]
          have : -(t*(k:ℝ)) + ((k+1:ℕ):ℝ)*(t+3*t^2) = t + 3*t^2*(k+1) := by push_cast; ring
          rw [this]

theorem tail_real (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : ℝ, HasSum (fun l : ℕ => if ¬centralWindow k l then ringKernel k l else 0) S ∧
      S ≤ 12 * exp (-(1/16)*sqrt k) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set e : ℝ := (k:ℝ)^(-(1/4):ℝ) / 8 with he
  have hr0 : 0 < (k:ℝ)^(-(1/4):ℝ) := rpow_pos_of_pos hk0 _
  have hr1 : (k:ℝ)^(-(1/4):ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1/8 := by rw [he]; linarith
  have hed : e * (k:ℝ)^(3/4:ℝ) = sqrt k / 8 := by
    rw [he, div_mul_eq_mul_div, ← rpow_add hk0, sqrt_eq_rpow]; norm_num
  have hee : e^2 * k = sqrt k / 64 := by
    have : ((k:ℝ)^(-(1/4):ℝ))^2 * k = sqrt k := by
      rw [← rpow_natCast, ← rpow_mul hk0.le]
      nth_rewrite 2 [← rpow_one (k:ℝ)]
      rw [← rpow_add hk0, sqrt_eq_rpow]; norm_num
    rw [he, div_pow, div_mul_eq_mul_div, this]; norm_num
  obtain ⟨S₁, hS₁, b₁⟩ := centred_moment k (t := e) (by linarith) he1
  obtain ⟨S₂, hS₂, b₂⟩ := centred_moment k (t := -e) (by linarith) (by linarith)
  have hb := (hS₁.add hS₂).mul_left (exp (-(sqrt k/8)))
  have hle : ∀ l : ℕ, (if ¬centralWindow k l then ringKernel k l else 0) ≤
      exp (-(sqrt k/8)) * (ringKernel k l * exp (e*((l:ℝ)-k)) +
        ringKernel k l * exp (-e*((l:ℝ)-k))) := by
    intro l
    have h0 := ringKernel_nonneg k l
    by_cases h' : centralWindow k l
    · rw [ite_eq_right (not_not.mpr h')]; positivity
    rw [ite_eq_left h']
    have h : (k:ℝ)^(3/4:ℝ) < |(l:ℝ)-k| := not_le.mp h'
    have hx : sqrt k/8 ≤ e*|(l:ℝ)-k| := by rw [← hed]; gcongr
    have key : 1 ≤ exp (-(sqrt k/8)) * (exp (e*((l:ℝ)-k)) + exp (-e*((l:ℝ)-k))) := by
      rw [mul_add, ← exp_add, ← exp_add]
      rcases abs_cases ((l:ℝ)-k) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hx
      · have : 1 ≤ exp (-(sqrt k/8) + e*((l:ℝ)-k)) := one_le_exp (by linarith)
        have := exp_pos (-(sqrt k/8) + -e*((l:ℝ)-k)); linarith
      · have : 1 ≤ exp (-(sqrt k/8) + -e*((l:ℝ)-k)) := one_le_exp (by linarith)
        have := exp_pos (-(sqrt k/8) + e*((l:ℝ)-k)); linarith
    calc ringKernel k l = ringKernel k l * 1 := (mul_one _).symm
      _ ≤ ringKernel k l * _ := mul_le_mul_of_nonneg_left key h0
      _ = _ := by ring
  have h0 : ∀ l : ℕ, 0 ≤ (if ¬centralWindow k l then ringKernel k l else 0) := by
    intro l; split_ifs <;> first | exact ringKernel_nonneg k l | exact le_rfl
  have hs := Summable.of_nonneg_of_le h0 hle hb.summable
  refine ⟨_, hs.hasSum, (hasSum_le hle hs.hasSum hb).trans ?_⟩
  have h3 : exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hk' : 3*e^2*(k+1) ≤ 3*sqrt k/64 + 3/64 := by nlinarith
  have c₁ : S₁ ≤ 2*(exp 1 * exp (3*sqrt k/64)) := by
    refine b₁.trans ?_
    rw [← exp_add]; exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have c₂ : S₂ ≤ 2*(exp 1 * exp (3*sqrt k/64)) := by
    refine b₂.trans ?_
    rw [← exp_add, neg_sq]; exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  calc exp (-(sqrt k/8))*(S₁+S₂)
      ≤ exp (-(sqrt k/8))*(4*(exp 1 * exp (3*sqrt k/64))) := by gcongr; linarith
    _ = 4*exp 1 * exp (-(sqrt k/8) + 3*sqrt k/64) := by rw [exp_add]; ring
    _ ≤ 12 * exp (-(1/16)*sqrt k) := by
        have := sqrt_nonneg (k:ℝ)
        gcongr <;> linarith

theorem tail_ennreal (k : ℕ) (hk : 1 ≤ k) :
    (∑' l : ℕ, if ¬centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) ≤
      ENNReal.ofReal (12*exp (-(1/16)*sqrt k)) := by
  obtain ⟨S, hS, hb⟩ := tail_real k hk
  have h0 : ∀ l : ℕ, 0 ≤ (if ¬centralWindow k l then ringKernel k l else 0) := by
    intro l; split_ifs <;> first | exact ringKernel_nonneg k l | exact le_rfl
  have e : ∀ l : ℕ, (if ¬centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) =
      ENNReal.ofReal (if ¬centralWindow k l then ringKernel k l else 0) := by
    intro l; split_ifs <;> simp
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hS.summable, hS.tsum_eq]
  exact ENNReal.ofReal_le_ofReal hb
end CriticalFK.P85
