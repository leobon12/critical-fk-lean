import CriticalFK.P58BoundaryBasic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58.Boundary
open S31 (brownLaw)
open S32

def incrementExponential {U : Window} (a T : ℝ) (h : Fld U) (x : ℝ) : ℝ :=
  Real.exp (criticalExponent * (circle h x T - circle h x a) - (T - a))

lemma increment_exponential_law (hA : S31.A2_BrownianSplitting)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {T : ℝ} (hT : a ≤ T) {x : ℝ} (hx : x ∈ K) :
    Integrable (fun h : Fld (S01.diskWindow z r) => incrementExponential a T h x)
      (S01.diskLaw z r) ∧
    (∫ h, incrementExponential a T h x ∂S01.diskLaw z r) = 1 := by
  obtain ⟨hm, hl, _, he⟩ := (hA (z : ℂ) r _ a (admissible_real_image ha) a le_rfl).1 (x : ℂ) ⟨x, hx, rfl⟩
  let t := (T - a).toNNReal
  have ht : (t : ℝ) = T - a := Real.coe_toNNReal _ (sub_nonneg.mpr hT)
  have heq : (fun h : Fld (S01.diskWindow z r) => incrementExponential a T h x) =ᵐ[S01.diskLaw z r]
      (fun h => Real.exp (criticalExponent * circlePath x a h t - criticalExponent ^ 2 * t / 2)) := by
    filter_upwards [he] with h hh
    rw [hh]
    simp only [ht, add_sub_cancel, incrementExponential, criticalExponent_sq, S32.circle]
    congr 1
    ring
  have hi := brown_exponential_integrable t criticalExponent
  rw [← hl] at hi
  have hme : Measurable (fun w : MoT.HalfPath => Real.exp (criticalExponent * w t - criticalExponent ^ 2 * t / 2)) :=
    (((MoT.S04L1.measurable_eval t).const_mul criticalExponent).sub_const _).exp
  have hi' := (integrable_map_measure hme.aestronglyMeasurable hm).mp hi
  refine ⟨hi'.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, ← integral_map hm hme.aestronglyMeasurable, hl,
    brown_exponential_integral]

lemma killed_remainder_bound {U : Window} (b δ a T : ℝ) (h : Fld U) (x : ℝ)
    (hδ : 0 ≤ δ) (hT : a ≤ T) :
    (if aliveEvent b a T h x then exponential (criticalExponent - δ) T h x *
      Real.exp (-2 * δ * deficit b h x T) else 0) ≤
    Real.exp (criticalExponent * b + a - δ * b - δ ^ 2 * T / 2) *
      incrementExponential a T h x := by
  by_cases hh : aliveEvent b a T h x
  · simp only [if_pos hh, S32.Kernel.exponential, incrementExponential, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h0 := hh a ⟨le_rfl, hT⟩
    have h1 := hh T ⟨hT, le_rfl⟩
    dsimp [S32.deficit, S32.Kernel.deficit] at h0 h1 ⊢
    have hsT := congrArg (fun x : ℝ => x * T) criticalExponent_sq
    have hsa := congrArg (fun x : ℝ => x * a) criticalExponent_sq
    have hmul := mul_nonneg criticalExponent_pos.le h0.le
    nlinarith [mul_nonneg hδ (le_of_lt h1)]
  · simp only [if_neg hh]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

end CriticalFK.P58.Boundary
