import CriticalFK.P41Visits
import CriticalFK.P41Weight

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

lemma integrable_rho (δ a R T : ℝ) :
    Integrable (fun w => brownRho δ a R w T) brownLaw :=
  (integrable_const _).sub (MoT.S04L1.isPreBrownianReal_wiener.integrable_eval _)

lemma integrable_exp_eval (c : ℝ) (t : ℝ≥0) :
    Integrable (fun w : MoT.HalfPath => Real.exp (c * w t)) brownLaw := by
  have h : Integrable (fun x : ℝ => Real.exp (c * x))
      (brownLaw.map (fun w : MoT.HalfPath => w t)) := by
    rw [MoT.S04L1.map_eval]
    exact integrable_exp_mul_gaussianReal c
  exact h.comp_measurable (MoT.S04L1.measurable_eval t)

lemma integrable_exp_rho (c δ a R T : ℝ) :
    Integrable (fun w => Real.exp (c * brownRho δ a R w T)) brownLaw := by
  have he : (fun w => Real.exp (c * brownRho δ a R w T)) =
      fun w : MoT.HalfPath => Real.exp (c * (R + δ * (T - a))) *
        Real.exp ((-c) * w (T - a).toNNReal) := by
    funext w
    rw [← Real.exp_add]
    congr 1
    unfold brownRho
    ring
  rw [he]
  exact (integrable_exp_eval (-c) _).const_mul _

lemma integrable_weight_rho (δ a R T : ℝ) :
    Integrable (fun w => weight δ (brownRho δ a R w T)) brownLaw := by
  by_cases h : δ = 0
  · simpa [h] using (integrable_rho 0 a R T).const_mul 2
  · simp only [weight, if_neg h]
    exact ((integrable_const 1).sub (integrable_exp_rho (-2 * δ) δ a R T)).div_const δ

lemma measurable_brownQ (δ a T : ℝ) : Measurable (brownQ δ a T) := by
  let E : Set (ℝ × MoT.HalfPath) := {p | p.2 ∈ brownGood δ a T p.1}
  have hE : MeasurableSet E := (isClosed_good δ a T).measurableSet
  have hm : Measurable (E.indicator (fun p : ℝ × MoT.HalfPath =>
      weight δ (brownRho δ a p.1 p.2 T))) :=
    ((continuous_weight δ).measurable.comp (continuous_rho δ a T).measurable).indicator hE
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := brownLaw)
  have he : (fun R => ∫ w, E.indicator (fun p : ℝ × MoT.HalfPath =>
      weight δ (brownRho δ a p.1 p.2 T)) (R, w) ∂brownLaw) = brownQ δ a T := by
    funext R
    rw [brownQ, ← integral_indicator (measurableSet_good δ a T R)]
    rfl
  rw [he] at hi
  exact hi.measurable

theorem B0_Measurability_of : CriticalFK.S31.B0_Measurability := by
  intro δ _ a _ T _ R
  exact ⟨measurableSet_alive δ a T R, measurableSet_good δ a T R,
    fun v _ => measurableSet_bad δ a v T R,
    integrable_weight_rho δ a R T, measurable_brownQ δ a T⟩

end CriticalFK.P41
