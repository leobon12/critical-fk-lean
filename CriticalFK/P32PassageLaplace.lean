import MoT.Pf.S22_G5
import MoT.Pf.S17_N17_5b

/-! The Laplace transform of Brownian first hitting times. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.Passage

open MoT.Lev MoT.Pf.S22_G5 MoT.Pf.S22_G5a

abbrev Hit (a : ℝ) (w : C(ℝ≥0, ℝ)) : ℝ≥0 :=
  MoT.Pf.S17_N17_5b.hit 0 (-a) w

lemma hit_eq_hitZero (a : ℝ) (w : C(ℝ≥0, ℝ)) :
    Hit a w = hitZero (X 1 0 a w) := by
  unfold Hit MoT.Pf.S17_N17_5b.hit hitZero
  congr 1
  ext t
  simp only [MoT.Pf.S17_N17_5b.driftP, ContinuousMap.coe_mk, zero_mul,
    add_zero, X_apply, Real.sqrt_one, one_mul, neg_zero, mem_setOf_eq]
  constructor <;> intro h <;> linarith

lemma measurable_hit (a : ℝ) : Measurable (Hit a) :=
  MoT.Pf.S17_N17_5b.measurable_hit 0 (-a)

lemma laplace_hit_pos {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∫ w, Real.exp (-q * (Hit a w : ℝ)) ∂wiener =
      Real.exp (-(Real.sqrt (2 * q) * a)) := by
  have hf : Measurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) => Real.exp (-q * p.1)) := by
    fun_prop
  have hm : Measurable (fun w => F (X 1 0 a w)) :=
    measurable_F.comp (measurable_X 1 0 a)
  have h1 : (∫ w, Real.exp (-q * (Hit a w : ℝ)) ∂wiener) =
      ∫ p, Real.exp (-q * p.1) ∂stoppedLaw 1 0 a := by
    rw [stoppedLaw_eq, integral_map hm.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun w => by simp only [hit_eq_hitZero, F]
  have h2 := stopped_tilt (v := 1) (d := 0) (q := q) (y := a)
    (by norm_num) (by norm_num) hq ha (Φ := fun _ => 1) measurable_const
  simp only [lintegral_one, measure_univ, one_mul, zero_pow (by decide : 2 ≠ 0),
    zero_add, mul_one, sub_zero, div_one] at h2
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h3
  rw [h1, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ => Real.exp_nonneg _) hf.aestronglyMeasurable, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_right h3.symm

#print axioms laplace_hit_pos

end CriticalFK.P32.Passage
