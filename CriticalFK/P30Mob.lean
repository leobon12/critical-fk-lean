import CriticalFK.P30SC3
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Basic

/-! P30: automorphisms of the disc; four points of the circle whose chords cross are moved to a
symmetric position. -/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace CriticalFK.P30

/-- The automorphism of the disc which moves `a` to the centre. -/
def mob (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

theorem mob_den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
  rw [← sub_eq_zero.1 h, norm_one] at h1; exact lt_irrefl _ h1

theorem mob_normSq {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 - normSq (mob a z) = (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
  have h' : normSq (1 - conj a * z) ≠ 0 := by rwa [Ne, normSq_eq_zero]
  rw [mob, normSq_div, eq_div_iff h', sub_mul, div_mul_cancel₀ _ h']
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  ring

theorem norm_mob_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖mob a z‖ ≤ 1 := by
  have h := mob_normSq (mob_den_ne ha hz)
  have h1 : 0 ≤ (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
    refine div_nonneg (mul_nonneg ?_ ?_) (normSq_nonneg _)
    · rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    · rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [← h, normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (mob a z)]

theorem norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have h0 := mob_den_ne ha hz.le
  have h := mob_normSq h0
  have h1 : 0 < (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
    refine div_pos (mul_pos ?_ ?_) (normSq_pos.2 h0)
    · rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    · rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [← h, normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (mob a z)]

theorem norm_mob_eq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖mob a z‖ = 1 := by
  have h := mob_normSq (mob_den_ne ha hz.le)
  rw [normSq_eq_norm_sq z, hz] at h
  rw [normSq_eq_norm_sq] at h
  have : ‖mob a z‖ ^ 2 = 1 := by simp at h; linarith
  nlinarith [norm_nonneg (mob a z)]

theorem mob_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : mob (-a) (mob a z) = z := by
  have h0 := mob_den_ne ha hz
  have h2 : 1 - conj (-a) * mob a z ≠ 0 := mob_den_ne (by simpa using ha) (norm_mob_le ha hz)
  have h3 : mob a z * (1 - conj a * z) = z - a := by rw [mob, div_mul_cancel₀ _ h0]
  rw [mob, div_eq_iff h2, map_neg]
  linear_combination h3

theorem continuousOn_mob {a : ℂ} (ha : ‖a‖ < 1) :
    ContinuousOn (mob a) (Metric.closedBall 0 1) := by
  unfold mob
  exact (by fun_prop : Continuous fun z => z - a).continuousOn.div
    (by fun_prop : Continuous fun z => 1 - conj a * z).continuousOn
    fun z hz => mob_den_ne ha (by simpa using hz)

theorem differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mob a) (Metric.ball 0 1) := by
  unfold mob
  exact (by fun_prop : Differentiable ℂ fun z => z - a).differentiableOn.div
    (by fun_prop : Differentiable ℂ fun z => 1 - conj a * z).differentiableOn
    fun z hz => mob_den_ne ha (by simpa using (mem_ball_zero_iff.1 hz).le)

theorem mob_sub {a z w : ℂ} (hz : 1 - conj a * z ≠ 0) (hw : 1 - conj a * w ≠ 0) :
    mob a z - mob a w = (z - w) * (1 - conj a * a) / ((1 - conj a * z) * (1 - conj a * w)) := by
  rw [mob, mob, div_sub_div _ _ hz hw]; congr 1; ring

/-- The square root of the cross ratio of four points. -/
def cross (p : Fin 4 → ℂ) : ℝ :=
  ‖p 0 - p 1‖ * ‖p 2 - p 3‖ / (‖p 0 - p 2‖ * ‖p 1 - p 3‖)

theorem cross_mob {a : ℂ} (ha : ‖a‖ < 1) {p : Fin 4 → ℂ} (hp : ∀ i, ‖p i‖ = 1)
    (h02 : p 0 ≠ p 2) (h13 : p 1 ≠ p 3) : cross (fun i => mob a (p i)) = cross p := by
  have hd : ∀ i, 1 - conj a * p i ≠ 0 := fun i => mob_den_ne ha (hp i).le
  have h1 : (1 : ℂ) - conj a * a ≠ 0 := mob_den_ne ha ha.le
  have n0 := norm_ne_zero_iff.2 (hd 0)
  have n1 := norm_ne_zero_iff.2 (hd 1)
  have n2 := norm_ne_zero_iff.2 (hd 2)
  have n3 := norm_ne_zero_iff.2 (hd 3)
  have n := norm_ne_zero_iff.2 h1
  have m02 := norm_ne_zero_iff.2 (sub_ne_zero.2 h02)
  have m13 := norm_ne_zero_iff.2 (sub_ne_zero.2 h13)
  simp only [cross]
  rw [mob_sub (hd 0) (hd 1), mob_sub (hd 2) (hd 3), mob_sub (hd 0) (hd 2), mob_sub (hd 1) (hd 3)]
  simp only [norm_div, norm_mul]
  generalize ‖1 - conj a * p 0‖ = d0 at *
  generalize ‖1 - conj a * p 1‖ = d1 at *
  generalize ‖1 - conj a * p 2‖ = d2 at *
  generalize ‖1 - conj a * p 3‖ = d3 at *
  generalize ‖1 - conj a * a‖ = d at *
  field_simp

/-- Two points whose chord contains `κ` become antipodal. -/
theorem exists_centre {κ : ℂ} (hκ : ‖κ‖ < 1) : ∃ a : ℂ, ‖a‖ < 1 ∧
    ∀ p q : ℂ, ‖p‖ = 1 → ‖q‖ = 1 → p + q = κ + conj κ * (p * q) → mob a q = -mob a p := by
  set s := Real.sqrt (1 - ‖κ‖ ^ 2)
  have hs2 : s ^ 2 = 1 - ‖κ‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg κ])
  have hs : 0 < s := Real.sqrt_pos.2 (by nlinarith [norm_nonneg κ])
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have hs1' : ((1 + s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs1.ne'
  refine ⟨κ / ((1 + s : ℝ) : ℂ), ?_, fun p q hp hq h => ?_⟩
  · rw [norm_div, norm_real, Real.norm_of_nonneg hs1.le, div_lt_one hs1]; linarith
  · set a := κ / ((1 + s : ℝ) : ℂ) with ha
    have ha1 : ‖a‖ < 1 := by
      rw [ha, norm_div, norm_real, Real.norm_of_nonneg hs1.le, div_lt_one hs1]; linarith
    have e1 : κ = a * ((1 + s : ℝ) : ℂ) := by rw [ha, div_mul_cancel₀ _ hs1']
    have e2 : conj κ = conj a * ((1 + s : ℝ) : ℂ) := by rw [e1, map_mul, conj_ofReal]
    have e3 : (1 + a * conj a) * ((1 + s : ℝ) : ℂ) = 2 := by
      have h3 : κ * conj κ = ((1 - s ^ 2 : ℝ) : ℂ) := by
        rw [mul_conj, normSq_eq_norm_sq, hs2]; push_cast; ring
      have h3' : a * ((1 + s : ℝ) : ℂ) * (conj a * ((1 + s : ℝ) : ℂ)) = ((1 - s ^ 2 : ℝ) : ℂ) := by
        rw [← e1, ← e2]; exact h3
      have h4 : a * conj a * ((1 + s : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) := by
        have : (a * conj a * ((1 + s : ℝ) : ℂ)) * ((1 + s : ℝ) : ℂ) =
            ((1 - s : ℝ) : ℂ) * ((1 + s : ℝ) : ℂ) := by
          calc _ = a * ((1 + s : ℝ) : ℂ) * (conj a * ((1 + s : ℝ) : ℂ)) := by ring
            _ = _ := by rw [h3']; push_cast; ring
        exact mul_right_cancel₀ hs1' this
      rw [add_mul, h4]; push_cast; ring
    have hp' := mob_den_ne ha1 hp.le
    have hq' := mob_den_ne ha1 hq.le
    have key : (q - a) * (1 - conj a * p) + (p - a) * (1 - conj a * q) = 0 := by
      refine mul_right_cancel₀ hs1' ?_
      have : ((q - a) * (1 - conj a * p) + (p - a) * (1 - conj a * q)) * ((1 + s : ℝ) : ℂ) =
          (p + q) * ((1 + a * conj a) * ((1 + s : ℝ) : ℂ)) -
            2 * (a * ((1 + s : ℝ) : ℂ) + conj a * ((1 + s : ℝ) : ℂ) * (p * q)) := by ring
      rw [this, e3, ← e1, ← e2, ← h]; ring
    rw [mob, mob, ← neg_div, div_eq_div_iff hq' hp']
    linear_combination key

/-- A point of the line through two points of the circle. -/
theorem chord_eq {p q κ : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {s : ℝ} (h : κ = p + (s : ℂ) * (q - p)) :
    p + q = κ + conj κ * (p * q) := by
  have hp' : conj p * p = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hp]; simp
  have hq' : conj q * q = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hq]; simp
  rw [h, map_add, map_mul, map_sub, conj_ofReal]
  linear_combination (-q + (s : ℂ) * q) * hp' - (s : ℂ) * p * hq'

end CriticalFK.P30
