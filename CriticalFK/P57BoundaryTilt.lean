import CriticalFK.P57BoundaryBasic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive)
open S32
lemma brownRho_addDrift {a T : ℝ} (haT : a ≤ T) (γ R : ℝ)
    (w : MoT.HalfPath) {s : ℝ} (hs : s ∈ Icc a T) :
    brownRho criticalExponent a R (MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w) s =
      brownRho (criticalExponent - γ) a R w s := by
  have hs0 : 0 ≤ s - a := sub_nonneg.mpr hs.1
  have hT0 : 0 ≤ T - a := sub_nonneg.mpr haT
  simp only [brownRho, MoT.Pf.S24_N7.addDrift, ContinuousMap.coe_mk,
    Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hT0,
    min_eq_left (sub_le_sub_right hs.2 a)]
  ring

lemma brownGood_addDrift {a T : ℝ} (haT : a ≤ T) (γ R : ℝ) (w : MoT.HalfPath) :
    MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w ∈ brownGood criticalExponent a T R ↔
      w ∈ brownGood (criticalExponent - γ) a T R := by
  exact forall₂_congr fun s hs => by rw [brownRho_addDrift haT γ R w hs]

lemma integral_tilt_good {a T : ℝ} (haT : a ≤ T) (γ R : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w, Real.exp (γ * w (T - a).toNNReal - γ ^ 2 * (T - a) / 2) *
      (if w ∈ brownGood criticalExponent a T R then f (brownRho criticalExponent a R w T) else 0) ∂brownLaw) =
      ∫ w in brownGood (criticalExponent - γ) a T R, f (brownRho (criticalExponent - γ) a R w T) ∂brownLaw := by
  have hm : Measurable (fun w => if w ∈ brownGood criticalExponent a T R then
      f (brownRho criticalExponent a R w T) else 0) :=
    Measurable.ite (measurableSet_brownGood criticalExponent a T R)
      (hf.comp (measurable_brownRho criticalExponent a R T)) measurable_const
  have he := integral_brownian_tilt γ (T - a).toNNReal hm
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr haT)] at he
  rw [he, ← integral_indicator (measurableSet_brownGood (criticalExponent - γ) a T R)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    simp only [brownGood_addDrift haT, brownRho_addDrift haT γ R w ⟨haT, le_rfl⟩]
    rfl

end CriticalFK.P57.Boundary
