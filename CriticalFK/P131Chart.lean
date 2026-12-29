import CriticalFK.P131Transfer
import CriticalFK.P121Grid
import CriticalFK.S04DefsCharts

/-! P131: the chart which moves the two ends of the half-plane to two real points, as an
automorphism of the closed disk, and the angle seen from the image of the far end. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal ComplexConjugate
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06

/-- `markChart a b` after the dilation by `l`: `0 ↦ a`, `∞ ↦ b`. -/
def psi (a b l : ℝ) (z : ℂ) : ℂ := S33P1.markChart a b ((l : ℂ) * z)

theorem psi_eq (a b l : ℝ) (z : ℂ) : psi a b l z = b - ((l : ℂ) * z + (((b - a)⁻¹ : ℝ) : ℂ))⁻¹ := rfl

theorem real_add_I (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e; simp at this
theorem real_sub_I (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e; simp at this

theorem I_add_one (x : ℝ) : 1 + Complex.I * (x : ℂ) ≠ 0 := fun e => by
  have := congrArg Complex.re e; simp at this
theorem I_sub_one (x : ℝ) : 1 - Complex.I * (x : ℂ) ≠ 0 := fun e => by
  have := congrArg Complex.re e; simp at this

theorem exp_arctan (X : ℝ) : Complex.exp ((2 * Real.arctan X : ℝ) * Complex.I) = (1 + Complex.I * X) / (1 - Complex.I * X) := by
  have h0 : (0 : ℝ) < 1 + X ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have h1 : Complex.exp ((Real.arctan X : ℝ) * Complex.I) = (1 + Complex.I * X) / ((√(1 + X ^ 2) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast; ring
  have h2 : (((√(1 + X ^ 2) : ℝ) : ℂ)) ^ 2 = (1 + Complex.I * X) * (1 - Complex.I * X) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0.le]; push_cast
    linear_combination ((X : ℂ) ^ 2) * Complex.I_sq
  rw [show ((2 * Real.arctan X : ℝ) : ℂ) * Complex.I = (Real.arctan X : ℝ) * Complex.I + (Real.arctan X : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_add, h1, div_mul_div_comm, ← sq, ← sq, h2, sq, mul_div_mul_left _ _ (I_add_one X)]

theorem cayley_real_mem (x : ℝ) : S04.cayley x ∈ boundaryCircle := by
  show ‖_‖ = 1
  rw [S04.cayley, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (real_add_I x))]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq_norm, sq_norm]; simp

/-- **The angle** of the real point `b - 1/u` seen from `b`, on the circle. -/
theorem turn_cayley (b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    turn (S04.cayley b) (S04.cayley ((b - u⁻¹ : ℝ) : ℂ)) = 1 / 2 + Real.arctan ((b ^ 2 + 1) * u - b) / Real.pi := by
  set X := (b ^ 2 + 1) * u - b with hX
  have hp := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan X
  have h2 := Real.arctan_lt_pi_div_two X
  have hr : 1 / 2 + Real.arctan X / Real.pi ∈ Ico (0 : ℝ) 1 := by
    constructor
    · have : -(1 / 2) ≤ Real.arctan X / Real.pi := by rw [le_div_iff₀ hp]; linarith
      linarith
    · have : Real.arctan X / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hp]; linarith
      linarith
  rw [← P91.turn_circleFrom (cayley_real_mem b) hr]
  congr 1
  unfold circleFrom
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have e1 : ((2 * Real.pi * (1 / 2 + Real.arctan X / Real.pi) : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I + (2 * Real.arctan X : ℝ) * Complex.I := by
    rw [show 2 * Real.pi * (1 / 2 + Real.arctan X / Real.pi) = Real.pi + 2 * Real.arctan X by field_simp]
    push_cast; ring
  rw [e1, Complex.exp_add, Complex.exp_pi_mul_I, exp_arctan]
  have n1 := real_add_I b
  have n2 := real_sub_I b
  have n3 := I_sub_one X
  have n4 := real_add_I (b - u⁻¹)
  have n5 : ((b : ℂ) + Complex.I) * u - 1 ≠ 0 := fun e => n4 (by
    push_cast
    have : ((b : ℂ) - (u : ℂ)⁻¹ + Complex.I) * u = 0 := by rw [← e, add_mul, sub_mul, inv_mul_cancel₀ hu']; ring
    exact (mul_eq_zero.1 this).resolve_right hu')
  have f1 : 1 + Complex.I * (X : ℂ) = Complex.I * (b + Complex.I) * ((b - Complex.I) * u - 1) := by
    rw [hX]; push_cast; linear_combination (1 + Complex.I * (u : ℂ)) * Complex.I_sq
  have f2 : 1 - Complex.I * (X : ℂ) = -Complex.I * (b - Complex.I) * ((b + Complex.I) * u - 1) := by
    rw [hX]; push_cast; linear_combination (1 - Complex.I * (u : ℂ)) * Complex.I_sq
  rw [f1, f2, S04.cayley, S04.cayley]
  push_cast at n4 ⊢
  have hI := Complex.I_ne_zero
  rw [show (b : ℂ) - (u : ℂ)⁻¹ - Complex.I = ((b - Complex.I) * u - 1) / u by field_simp; ring,
    show (b : ℂ) - (u : ℂ)⁻¹ + Complex.I = ((b + Complex.I) * u - 1) / u by field_simp; ring]
  field_simp

/-! ## The automorphism of the disk -/

def cU (a b l : ℝ) : ℂ := ((l - b * (b - a)⁻¹ + 1 : ℝ) : ℂ) + ((b * l + (b - a)⁻¹ : ℝ) : ℂ) * Complex.I
def cV (a b l : ℝ) : ℂ := ((l + b * (b - a)⁻¹ - 1 : ℝ) : ℂ) + ((b * l - (b - a)⁻¹ : ℝ) : ℂ) * Complex.I

theorem norm_UV (a b l : ℝ) : ‖cU a b l‖ ^ 2 = ‖cV a b l‖ ^ 2 + 4 * l := by
  rw [sq_norm, sq_norm]; simp [cU, cV]; ring

theorem U_ne (a b : ℝ) {l : ℝ} (hl : 0 < l) : cU a b l ≠ 0 := fun e => by
  have := norm_UV a b l
  rw [e, norm_zero] at this
  nlinarith [sq_nonneg ‖cV a b l‖]

theorem V_lt_U (a b : ℝ) {l : ℝ} (hl : 0 < l) : ‖cV a b l‖ < ‖cU a b l‖ := by
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_UV]; linarith

/-- The automorphism of the disk which reads `psi a b l`. -/
def aut (a b : ℝ) {l : ℝ} (hl : 0 < l) : DiskAut :=
  ⟨(-(cV a b l / cU a b l), -(cU a b l / conj (cU a b l))), by
    have h0 := norm_pos_iff.2 (U_ne a b hl)
    refine ⟨?_, ?_⟩
    · show ‖-(cV a b l / cU a b l)‖ < 1
      rw [norm_neg, norm_div, div_lt_one h0]; exact V_lt_U a b hl
    · show ‖-(cU a b l / conj (cU a b l))‖ = 1
      rw [norm_neg, norm_div, RCLike.norm_conj, div_self h0.ne']⟩

theorem den_ne (a b : ℝ) {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ ≤ 1) : conj (cU a b l) + conj (cV a b l) * z ≠ 0 := fun e => by
  have h1 : ‖conj (cU a b l)‖ = ‖conj (cV a b l) * z‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, RCLike.norm_conj, RCLike.norm_conj] at h1
  have := V_lt_U a b hl
  nlinarith [norm_nonneg (cV a b l), norm_nonneg z]

theorem aut_apply (a b : ℝ) {l : ℝ} (hl : 0 < l) (z : ℂ) :
    autMap (aut a b hl) z = -(cU a b l * z + cV a b l) / (conj (cU a b l) + conj (cV a b l) * z) := by
  have h0 := U_ne a b hl
  have h1 : conj (cU a b l) ≠ 0 := (map_ne_zero _).2 h0
  have e : autMap (aut a b hl) z = -(cU a b l / conj (cU a b l)) * (z - -(cV a b l / cU a b l)) /
      (1 - conj (-(cV a b l / cU a b l)) * z) := rfl
  rw [e, map_neg, map_div₀, show (1 : ℂ) - -(conj (cV a b l) / conj (cU a b l)) * z =
    (conj (cU a b l) + conj (cV a b l) * z) / conj (cU a b l) by field_simp; ring]
  rw [div_div_eq_mul_div]
  congr 1
  field_simp; ring

theorem conj_U (a b l : ℝ) : conj (cU a b l) = ((l - b * (b - a)⁻¹ + 1 : ℝ) : ℂ) - ((b * l + (b - a)⁻¹ : ℝ) : ℂ) * Complex.I := by
  simp only [cU, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
theorem conj_V (a b l : ℝ) : conj (cV a b l) = ((l + b * (b - a)⁻¹ - 1 : ℝ) : ℂ) - ((b * l - (b - a)⁻¹ : ℝ) : ℂ) * Complex.I := by
  simp only [cV, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- On the closed half-plane, off the preimage of `∞`. -/
theorem aut_cayley (a b : ℝ) {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : 0 ≤ z.im)
    (hu : (l : ℂ) * z + (((b - a)⁻¹ : ℝ) : ℂ) ≠ 0) :
    autMap (aut a b hl) (S04.cayley z) = S04.cayley (psi a b l z) := by
  have hzI := add_I_ne hz
  rw [aut_apply, psi_eq]
  have hd := den_ne a b hl (cayley_le hz)
  rw [conj_U, conj_V] at hd ⊢
  generalize hc : (b - a)⁻¹ = c at *
  set u : ℂ := (l : ℂ) * z + (c : ℂ) with hu0
  -- the denominator
  have e1 : (((l - b * c + 1 : ℝ) : ℂ) - ((b * l + c : ℝ) : ℂ) * Complex.I + (((l + b * c - 1 : ℝ) : ℂ) - ((b * l - c : ℝ) : ℂ) * Complex.I) * S04.cayley z) *
      (z + Complex.I) = -2 * Complex.I * ((b + Complex.I) * u - 1) := by
    rw [S04.cayley, add_mul, mul_assoc, div_mul_cancel₀ _ hzI, hu0]; push_cast
    linear_combination (2 * (l : ℂ) * z) * Complex.I_sq
  have e2 : (cU a b l * S04.cayley z + cV a b l) * (z + Complex.I) = 2 * Complex.I * ((b - Complex.I) * u - 1) := by
    rw [S04.cayley, add_mul, mul_assoc, div_mul_cancel₀ _ hzI, hu0, cU, cV, hc]; push_cast
    linear_combination (2 * (l : ℂ) * z) * Complex.I_sq
  have n5 : ((b : ℂ) + Complex.I) * u - 1 ≠ 0 := fun e => by
    rw [e, mul_zero] at e1
    exact (mul_ne_zero hd hzI) e1
  rw [← mul_div_mul_right _ _ hzI, e1, neg_mul, e2, S04.cayley,
    show (b : ℂ) - u⁻¹ - Complex.I = ((b - Complex.I) * u - 1) / u by field_simp; ring,
    show (b : ℂ) - u⁻¹ + Complex.I = ((b + Complex.I) * u - 1) / u by field_simp; ring]
  have hI := Complex.I_ne_zero
  field_simp

theorem aut_den (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - star g.1.1 * z ≠ 0 := fun e => by
  have h1 : ‖star g.1.1 * z‖ = 1 := by rw [← sub_eq_zero.1 e, norm_one]
  rw [norm_mul, norm_star] at h1
  nlinarith [g.2.1, norm_nonneg g.1.1, norm_nonneg z]

theorem aut_continuous (g : DiskAut) : ContinuousOn (autMap g) (Metric.closedBall 0 1) := by
  unfold autMap
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => aut_den g (mem_closedBall_zero_iff.1 hz)

theorem normSq_c (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem aut_norm (g : DiskAut) (z : ℂ) :
    ‖1 - star g.1.1 * z‖ ^ 2 - ‖g.1.2 * (z - g.1.1)‖ ^ 2 = (1 - ‖g.1.1‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  rw [norm_mul, g.2.2, one_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, normSq_c, normSq_c, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sub, normSq_c, normSq_c]
  simp only [map_sub, map_mul, map_one, Complex.star_def, Complex.conj_conj, Complex.ofReal_one]
  ring

theorem aut_maps (g : DiskAut) : MapsTo (autMap g) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz => by
  have hz := mem_closedBall_zero_iff.1 hz
  have h0 := norm_pos_iff.2 (aut_den g hz)
  rw [mem_closedBall_zero_iff, autMap, norm_div, div_le_one h0]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0.le two_ne_zero).1 ?_
  have := aut_norm g z
  have h1 : 0 ≤ (1 - ‖g.1.1‖ ^ 2) * (1 - ‖z‖ ^ 2) := mul_nonneg
    (by nlinarith [g.2.1, norm_nonneg g.1.1]) (by nlinarith [norm_nonneg z])
  linarith

theorem aut_inv (g : DiskAut) {q : ℂ} (hq : ‖q‖ ≤ 1) : autMap g (autInv g q) = q := by
  have h2 : g.1.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [g.2.2]; exact one_ne_zero)
  have h3 : 1 + star g.1.1 * (q / g.1.2) ≠ 0 := by
    have := aut_den g (z := -(q / g.1.2)) (by rw [norm_neg, norm_div, g.2.2, div_one]; exact hq)
    rwa [mul_neg, sub_neg_eq_add] at this
  have h4 : 1 - star g.1.1 * g.1.1 ≠ 0 := aut_den g g.2.1.le
  unfold autMap autInv
  have e1 : (q / g.1.2 + g.1.1) / (1 + star g.1.1 * (q / g.1.2)) - g.1.1 =
      q / g.1.2 * (1 - star g.1.1 * g.1.1) / (1 + star g.1.1 * (q / g.1.2)) := by
    rw [eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]; ring
  have e2 : 1 - star g.1.1 * ((q / g.1.2 + g.1.1) / (1 + star g.1.1 * (q / g.1.2))) =
      (1 - star g.1.1 * g.1.1) / (1 + star g.1.1 * (q / g.1.2)) := by
    rw [eq_div_iff h3, sub_mul, mul_assoc, div_mul_cancel₀ _ h3]; ring
  rw [e1, e2, ← mul_div_assoc, div_div_div_cancel_right₀ h3, ← mul_assoc, mul_div_cancel₀ _ h2, mul_div_cancel_right₀ _ h4]

theorem measurable_autMap (g : DiskAut) : Measurable (autMap g) := by unfold autMap; fun_prop
theorem measurable_autInv (g : DiskAut) : Measurable (autInv g) := by unfold autInv; fun_prop

end CriticalFK.P131
