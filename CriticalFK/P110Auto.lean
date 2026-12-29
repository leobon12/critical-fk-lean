import CriticalFK.P110Mob
import CriticalFK.P110Shift
import CriticalFK.P88Act
import CriticalFK.P91Circle
import CriticalFK.P91Boundary

/-! P110: the chart of an auxiliary mark is an automorphism of the closed disk, for every position of the centre. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real ComplexConjugate
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.P88

/-- Half of the angle from `x` to `y`. -/
def mid (x y : ℂ) : ℂ := Complex.exp ((π * turn x y : ℝ) * Complex.I)

variable {x y m : ℂ} {ρ : ℝ}

theorem mid_norm (x y : ℂ) : ‖mid x y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem turn_pos (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) (h : x ≠ y) : 0 < turn x y := by
  refine lt_of_le_of_ne (P91.turn_mem x y).1 fun h0 => h ?_
  have := P91.circleFrom_turn hx hy
  rwa [← h0, P91.circleFrom_zero] at this

theorem mid_im (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) (h : x ≠ y) : 0 < (mid x y).im := by
  unfold mid
  rw [Complex.exp_ofReal_mul_I_im]
  have h1 := turn_pos hx hy h
  have h2 := (P91.turn_mem x y).2
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem mid_sq (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) : x * mid x y ^ 2 = y := by
  have h := P91.circleFrom_turn hx hy
  unfold circleFrom at h
  conv_rhs => rw [← h]
  unfold mid
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

theorem mid_from (x y : ℂ) : circleFrom x (turn x y / 2) = x * mid x y := by
  unfold circleFrom mid
  congr 3
  push_cast; ring

/-! ### The automorphism -/

theorem den1 (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) : 1 - Complex.I * ρ * m ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this
  nlinarith [mul_pos hρ hm]

theorem den2 (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) : m + Complex.I * ρ ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem unit_conj (hm1 : ‖m‖ = 1) : m * conj m = 1 := unit_mul_conj hm1

theorem conj_a (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) :
    conj ((1 + Complex.I * ρ * m) / (1 - Complex.I * ρ * m)) = (m - Complex.I * ρ) / (m + Complex.I * ρ) := by
  have h1 := den1 hm1 hm hρ
  have h2 := den2 hm1 hm hρ
  have hu := unit_conj hm1
  have h3 : 1 + Complex.I * ρ * conj m ≠ 0 := fun h => h2 (by linear_combination m * h - Complex.I * ρ * hu)
  rw [map_div₀, map_add, map_sub, map_mul, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_mul,
    sub_neg_eq_add, div_eq_div_iff h3 h2]
  linear_combination (-2 * Complex.I * ρ) * hu

theorem a_lt (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) :
    ‖(1 + Complex.I * ρ * m) / (1 - Complex.I * ρ * m)‖ < 1 := by
  rw [← normSq_lt, map_div₀, div_lt_one (Complex.normSq_pos.2 (den1 hm1 hm hρ))]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  nlinarith [mul_pos hρ hm]

theorem u_norm (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) :
    ‖x * m * (Complex.I * ρ * m - 1) / (m + Complex.I * ρ)‖ = 1 := by
  have h1 := den1 hm1 hm hρ
  have h2 := den2 hm1 hm hρ
  have hu := unit_conj hm1
  have h3 : m + Complex.I * ρ = m * conj (1 - Complex.I * ρ * m) := by
    rw [map_sub, map_mul, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal]
    linear_combination (-Complex.I * ρ) * hu
  rw [norm_div, norm_mul, norm_mul, hx, hm1, one_mul, one_mul, h3, norm_mul, hm1, one_mul, RCLike.norm_conj,
    ← norm_neg (1 - Complex.I * ρ * m), neg_sub, div_self]
  exact norm_ne_zero_iff.2 fun h => h1 (by linear_combination -h)

/-- The automorphism which takes `-1` to `x`, `1` to `x m²` and dilates by `ρ`. -/
def aut (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) : DiskAut :=
  ⟨((1 + Complex.I * ρ * m) / (1 - Complex.I * ρ * m), x * m * (Complex.I * ρ * m - 1) / (m + Complex.I * ρ)),
    a_lt hm1 hm hρ, u_norm hx hm1 hm hρ⟩

theorem uncayley_im {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (uncayley z).im := by
  have e : (uncayley z).im = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
    unfold uncayley
    rw [Complex.div_im]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    ring
  rw [e]
  exact div_nonneg (sub_nonneg.2 (normSq_le.2 hz)) (Complex.normSq_nonneg _)

theorem aut_apply (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) :
    autMap (aut hx hm1 hm hρ) z = Mo x m (ρ * uncayley z) := by
  have d1 := den1 hm1 hm hρ
  have d2 := den2 hm1 hm hρ
  have d3 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have d4 := one_sub_ne (aut hx hm1 hm hρ).2.1 hz
  have d5 : (ρ : ℂ) * uncayley z + m ≠ 0 := mo_den hm (by
    rw [Complex.im_ofReal_mul]; exact mul_nonneg hρ.le (uncayley_im hz))
  rw [autMap_def]
  simp only [aut] at d4 ⊢
  rw [conj_a hm1 hm hρ] at d4 ⊢
  unfold Mo uncayley at *
  have e1 : 1 - (m - Complex.I * ρ) / (m + Complex.I * ρ) * z =
      (m + Complex.I * ρ - (m - Complex.I * ρ) * z) / (m + Complex.I * ρ) := by field_simp
  have d6 : m + Complex.I * ρ - (m - Complex.I * ρ) * z ≠ 0 := fun h => d4 (by rw [e1, h, zero_div])
  have e2 : (ρ : ℂ) * (Complex.I * (1 + z) / (1 - z)) + m =
      (m + Complex.I * ρ - (m - Complex.I * ρ) * z) / (1 - z) := by field_simp; ring
  have e3 : m * ((ρ : ℂ) * (Complex.I * (1 + z) / (1 - z))) + 1 =
      ((1 + Complex.I * ρ * m) + z * (Complex.I * ρ * m - 1)) / (1 - z) := by field_simp; ring
  rw [e1, e2, e3]
  have e4 : z - (1 + Complex.I * ρ * m) / (1 - Complex.I * ρ * m) =
      (z * (1 - Complex.I * ρ * m) - (1 + Complex.I * ρ * m)) / (1 - Complex.I * ρ * m) := by field_simp
  rw [e4]
  have e5 : Complex.I * ρ * m - 1 = -(1 - Complex.I * ρ * m) := by ring
  have e6 : (1 + Complex.I * ρ * m) + z * (Complex.I * ρ * m - 1) =
      -(z * (1 - Complex.I * ρ * m) - (1 + Complex.I * ρ * m)) := by ring
  rw [e6, e5]
  generalize z * (1 - Complex.I * ρ * m) - (1 + Complex.I * ρ * m) = N
  generalize 1 - Complex.I * ρ * m = A at d1
  generalize m + Complex.I * ρ - (m - Complex.I * ρ) * z = E at d6
  generalize m + Complex.I * ρ = B at d2
  generalize 1 - z = F at d3
  field_simp

theorem aut_one (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) :
    autMap (aut hx hm1 hm hρ) 1 = x * m ^ 2 := by
  have d1 := den1 hm1 hm hρ
  have d2 := den2 hm1 hm hρ
  have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hI := Complex.I_ne_zero
  rw [autMap_def]
  simp only [aut]
  rw [conj_a hm1 hm hρ]
  have e1 : 1 - (m - Complex.I * ρ) / (m + Complex.I * ρ) * 1 = 2 * Complex.I * ρ / (m + Complex.I * ρ) := by
    field_simp; ring
  have e2 : 1 - (1 + Complex.I * ρ * m) / (1 - Complex.I * ρ * m) = -(2 * Complex.I * ρ * m) / (1 - Complex.I * ρ * m) := by
    field_simp; ring
  rw [e1, e2, show Complex.I * ρ * m - 1 = -(1 - Complex.I * ρ * m) by ring]
  generalize 1 - Complex.I * ρ * m = A at d1
  generalize m + Complex.I * ρ = B at d2
  field_simp

theorem aut_neg_one (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hρ : 0 < ρ) :
    autMap (aut hx hm1 hm hρ) (-1) = x := by
  rw [aut_apply hx hm1 hm hρ (by simp) (by norm_num)]
  have h : m ≠ 0 := ne_zero_of_norm hm1
  unfold Mo uncayley
  field_simp
  simp
  ring

/-! ### The chart with two marks -/

theorem cayley_cinv_ne {x : ℂ} (hx1 : x ≠ 1) (hx : ‖x‖ = 1) : ∃ a : ℝ, x = S04.cayley a ∧ uncayley x = a := by
  refine ⟨(uncayley x).re, ?_, ?_⟩
  all_goals
    have h0 : (uncayley x).im = 0 := by
      have e : (uncayley x).im = (1 - Complex.normSq x) / Complex.normSq (1 - x) := by
        unfold uncayley
        rw [Complex.div_im]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        ring
      rw [e, Complex.normSq_eq_norm_sq x, hx]; simp
    have h1 : (((uncayley x).re : ℝ) : ℂ) = uncayley x := Complex.ext (by simp) (by simp [h0])
  · rw [h1, cayley_uncayley hx1]
  · exact h1.symm

/-- The two charts with the marks `a` and `b` at the ends differ by a dilation. -/
theorem mo_mark {a b : ℝ} (hab : a ≠ b) (hm1 : ‖m‖ = 1) (hm : 0 < m.im)
    (hb : S04.cayley a * m ^ 2 = S04.cayley b) {z : ℂ} (hz : 0 < z.im) :
    uncayley (Mo (S04.cayley a) m z) = S33P1.markChart a b (((m.im * (b ^ 2 + 1))⁻¹ : ℝ) * z) := by
  have hI : ∀ c : ℝ, (c : ℂ) + Complex.I ≠ 0 := P91.den_ne
  have hI' : ∀ c : ℝ, (c : ℂ) - Complex.I ≠ 0 := fun c h => by
    have := congrArg Complex.im h
    simp at this
  have hsq : ∀ c : ℝ, ((c : ℂ) + Complex.I) * (c - Complex.I) = ((c ^ 2 + 1 : ℝ) : ℂ) := fun c => by
    push_cast; linear_combination -Complex.I_sq
  have h0 : m ≠ 0 := ne_zero_of_norm hm1
  -- the number `r = m (b + i)/(a + i)` is real
  have hr2 : (m * (b + Complex.I) / (a + Complex.I)) ^ 2 = (((b ^ 2 + 1) / (a ^ 2 + 1) : ℝ) : ℂ) := by
    have hb' : ((a : ℂ) - Complex.I) * m ^ 2 * (b + Complex.I) = (b - Complex.I) * (a + Complex.I) := by
      unfold S04.cayley at hb
      rw [div_mul_eq_mul_div, div_eq_div_iff (hI a) (hI b)] at hb
      exact hb
    rw [Complex.ofReal_div, ← hsq a, ← hsq b, div_pow, div_eq_div_iff (pow_ne_zero 2 (hI a)) (mul_ne_zero (hI a) (hI' a))]
    linear_combination ((a : ℂ) + Complex.I) * (b + Complex.I) * hb'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, m * (b + Complex.I) / (a + Complex.I) = r := by
    set w := m * (b + Complex.I) / (a + Complex.I)
    have hq : 0 < (b ^ 2 + 1) / (a ^ 2 + 1) := by positivity
    have h1 := congrArg Complex.im hr2
    have h2 := congrArg Complex.re hr2
    rw [sq, Complex.mul_im, Complex.ofReal_im] at h1
    rw [sq, Complex.mul_re, Complex.ofReal_re] at h2
    have h3 : w.re * w.im = 0 := by linarith
    refine ⟨w.re, Complex.ext (by simp) ?_⟩
    rw [Complex.ofReal_im]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4] at h2; nlinarith [mul_self_nonneg w.im]
    · exact h4
  have hm' : m = r * (a + Complex.I) / (b + Complex.I) := by
    rw [← hr]; field_simp [hI a, hI b]
  have him : m.im = r * (b - a) / (b ^ 2 + 1) := by
    have e : m = ((r / (b ^ 2 + 1) : ℝ) : ℂ) * ((a + Complex.I) * (b - Complex.I)) := by
      have h1 : (((b ^ 2 + 1 : ℝ)) : ℂ) ≠ 0 := by rw [← hsq b]; exact mul_ne_zero (hI b) (hI' b)
      rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff h1, ← hsq b, hm']
      field_simp [hI b]
    rw [e, Complex.im_ofReal_mul]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hb1 : (0 : ℝ) < b ^ 2 + 1 := by positivity
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hr0 : r ≠ 0 := fun h => by rw [him, h] at hm; simp at hm
  have hl : m.im * (b ^ 2 + 1) = r * (b - a) := by rw [him]; field_simp
  rw [hl]
  have hl0 : 0 < (r * (b - a))⁻¹ := by rw [← hl]; positivity
  have hzr : z + r ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hbac : (b : ℂ) - a ≠ 0 := by exact_mod_cast hba
  have hv : S33P1.markChart a b (((r * (b - a))⁻¹ : ℝ) * z) = (b * z + a * r) / (z + r) := by
    unfold S33P1.markChart
    push_cast
    have e : ((r : ℂ) * (b - a))⁻¹ * z + (b - a : ℂ)⁻¹ = (z + r) / (r * (b - a)) := by field_simp
    rw [e, inv_div, eq_div_iff hzr, sub_mul, div_mul_cancel₀ _ hzr]
    ring
  have hvim : 0 < (S33P1.markChart a b (((r * (b - a))⁻¹ : ℝ) * z)).im :=
    (S33P1.conf_mark a b).maps (S03F1.mem_half.2 (by rw [Complex.im_ofReal_mul]; positivity))
  rw [← uncayley_cayley hvim.le]
  congr 1
  have hvi : S33P1.markChart a b (((r * (b - a))⁻¹ : ℝ) * z) + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith
  rw [hv] at hvi ⊢
  have hD : (b + Complex.I) * z + r * (a + Complex.I) ≠ 0 := fun h => hvi (by
    rw [div_add' _ _ _ hzr, div_eq_zero_iff]; left; linear_combination h)
  have hzm : z + m ≠ 0 := mo_den hm hz.le
  have e1 : S04.cayley ((b * z + a * r) / (z + r)) =
      ((b - Complex.I) * z + r * (a - Complex.I)) / ((b + Complex.I) * z + r * (a + Complex.I)) := by
    unfold S04.cayley
    have q1 : (b * z + a * r) / (z + r) - Complex.I = ((b - Complex.I) * z + r * (a - Complex.I)) / (z + r) := by
      rw [eq_div_iff hzr, sub_mul, div_mul_cancel₀ _ hzr]; ring
    have q2 : (b * z + a * r) / (z + r) + Complex.I = ((b + Complex.I) * z + r * (a + Complex.I)) / (z + r) := by
      rw [eq_div_iff hzr, add_mul, div_mul_cancel₀ _ hzr]; ring
    rw [q1, q2, div_div_div_cancel_right₀ hzr]
  rw [e1]
  have hr3 : (r : ℂ) ^ 2 * ((a + Complex.I) * (a - Complex.I)) = (b + Complex.I) * (b - Complex.I) := by
    rw [hr] at hr2
    rw [hr2, hsq a, hsq b, ← Complex.ofReal_mul]
    congr 1
    field_simp
  unfold Mo
  have hzm' : z + m = ((b + Complex.I) * z + r * (a + Complex.I)) / (b + Complex.I) := by
    rw [hm']; field_simp [hI b]
  rw [hzm', div_eq_div_iff (div_ne_zero hD (hI b)) hD]
  have e2 : S04.cayley a * m * (m * z + 1) = ((b - Complex.I) * z + r * (a - Complex.I)) / (b + Complex.I) := by
    rw [eq_div_iff (hI b)]
    unfold S04.cayley
    rw [hm']
    have h1 := hI a
    have h2 := hI b
    field_simp
    linear_combination z * hr3
  rw [e2]
  ring

end CriticalFK.P110
