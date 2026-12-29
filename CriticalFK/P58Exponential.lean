import CriticalFK.P58Ceilings

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma brown_exponential_integrable (t : ℝ≥0) (a : ℝ) :
    Integrable (fun w : MoT.HalfPath => Real.exp (a * w t - a ^ 2 * t / 2)) brownLaw := by
  have hm := MoT.S04L1.measurable_eval t
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := t) a
  rw [← MoT.S04L1.map_eval t] at hi
  have hi' := (integrable_map_measure (by fun_prop) hm.aemeasurable).mp hi
  simpa only [Function.comp_apply, Real.exp_sub] using hi'.div_const (Real.exp (a ^ 2 * t / 2))

lemma brown_exponential_integral (t : ℝ≥0) (a : ℝ) :
    (∫ w : MoT.HalfPath, Real.exp (a * w t - a ^ 2 * t / 2) ∂brownLaw) = 1 := by
  simp_rw [Real.exp_sub]
  rw [integral_div]
  have hm := MoT.S04L1.measurable_eval t
  have hi : (∫ w : MoT.HalfPath, Real.exp (a * w t) ∂brownLaw) =
      Real.exp (t * a ^ 2 / 2) := by
    rw [← integral_map hm.aemeasurable
      (f := fun y : ℝ => Real.exp (a * y)) (by fun_prop), MoT.S04L1.map_eval]
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := t)) a
  rw [hi, mul_comm (a ^ 2) (t : ℝ), div_self (Real.exp_ne_zero _)]

def incrementExponential {U : Window} (a T : ℝ) (h : Fld U) (x : ℂ) : ℝ :=
  Real.exp (2 * (circle h x T - circle h x a) - 2 * (T - a))

lemma increment_exponential_law (hA : A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {T : ℝ} (hT : a ≤ T) {x : ℂ} (hx : x ∈ K) :
    Integrable (fun h : Fld (S01.diskWindow z r) => incrementExponential a T h x)
      (S01.diskLaw z r) ∧
    (∫ h, incrementExponential a T h x ∂S01.diskLaw z r) = 1 := by
  obtain ⟨hm, hl, _, he⟩ := (hA z r K a ha a le_rfl).1 x hx
  let t := (T - a).toNNReal
  have ht : (t : ℝ) = T - a := Real.coe_toNNReal _ (sub_nonneg.mpr hT)
  have heq : (fun h : Fld (S01.diskWindow z r) => incrementExponential a T h x) =ᵐ[S01.diskLaw z r]
      (fun h => Real.exp (2 * circlePath x a h t - (2 : ℝ) ^ 2 * t / 2)) := by
    filter_upwards [he] with h hh
    rw [hh]
    simp only [ht, add_sub_cancel, incrementExponential]
    congr 1
    ring
  have hi := brown_exponential_integrable t 2
  rw [← hl] at hi
  have hme : Measurable (fun w : MoT.HalfPath => Real.exp (2 * w t - (2 : ℝ) ^ 2 * t / 2)) :=
    (((MoT.S04L1.measurable_eval t).const_mul 2).sub_const _).exp
  have hi' := (integrable_map_measure hme.aestronglyMeasurable hm).mp hi
  refine ⟨hi'.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, ← integral_map hm hme.aestronglyMeasurable, hl,
    brown_exponential_integral]

lemma killed_remainder_bound {U : Window} (b δ a T : ℝ) (h : Fld U) (x : ℂ)
    (hδ : 0 ≤ δ) (hT : a ≤ T) :
    (if aliveEvent b a T h x then exponential (2 - δ) T h x *
      Real.exp (-2 * δ * deficit b h x T) else 0) ≤
    Real.exp (2 * b + 2 * a - δ * b - δ ^ 2 * T / 2) *
      incrementExponential a T h x := by
  by_cases hh : aliveEvent b a T h x
  · simp only [if_pos hh, exponential, incrementExponential, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h0 := hh a ⟨le_rfl, hT⟩
    have h1 := hh T ⟨hT, le_rfl⟩
    dsimp [deficit] at *
    nlinarith [mul_nonneg hδ (le_of_lt h1)]
  · simp only [if_neg hh]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

end CriticalFK.P58
