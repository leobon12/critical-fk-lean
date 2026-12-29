import CriticalFK.P57Basic
import MoT.Pf.S24_N7a

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma measurableSet_brownGood_joint (δ a T : ℝ) :
    MeasurableSet {p : ℝ × MoT.HalfPath | p.2 ∈ brownGood δ a T p.1} := by
  apply IsClosed.measurableSet
  change IsClosed {p : ℝ × MoT.HalfPath | ∀ s ∈ Icc a T,
    barrier s ≤ brownRho δ a p.1 p.2 s}
  simp only [setOf_forall]
  refine isClosed_iInter fun (s : ℝ) => isClosed_iInter fun (_ : s ∈ Icc a T) => ?_
  exact isClosed_le continuous_const
    ((continuous_fst.add continuous_const).sub
      ((continuous_eval_const _).comp continuous_snd))

lemma measurableSet_brownGood (δ a T R : ℝ) : MeasurableSet (brownGood δ a T R) :=
  (measurableSet_brownGood_joint δ a T).preimage (measurable_const.prodMk measurable_id)

lemma measurable_brownRho (δ a R T : ℝ) :
    Measurable (fun w => brownRho δ a R w T) :=
  measurable_const.sub (MoT.S04L1.measurable_eval _)

lemma integral_brownian_tilt (γ : ℝ) (t : ℝ≥0) {f : MoT.HalfPath → ℝ}
    (hf : Measurable f) :
    (∫ w, Real.exp (γ * w t - γ ^ 2 * (t : ℝ) / 2) * f w ∂brownLaw) =
      ∫ w, f (MoT.Pf.S24_N7.addDrift γ t w) ∂brownLaw := by
  have h := MoT.Pf.S24_N7.wiener_tilt γ t
  rw [MoT.S04L1.wiener_eq'] at h
  calc
    _ = ∫ w, f w ∂brownLaw.withDensity (MoT.Pf.S24_N7.dens γ t) := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (MoT.Pf.S24_N7.meas_dens γ t) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp [MoT.Pf.S24_N7.dens, Real.exp_nonneg]
    _ = _ := by
      rw [h]
      exact integral_map (MoT.Pf.S24_N7.meas_addDrift γ t).aemeasurable
        hf.aestronglyMeasurable

lemma brownRho_addDrift {a T : ℝ} (haT : a ≤ T) (γ R : ℝ)
    (w : MoT.HalfPath) {s : ℝ} (hs : s ∈ Icc a T) :
    brownRho 2 a R (MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w) s =
      brownRho (2 - γ) a R w s := by
  have hs0 : 0 ≤ s - a := sub_nonneg.mpr hs.1
  have hT0 : 0 ≤ T - a := sub_nonneg.mpr haT
  simp only [brownRho, MoT.Pf.S24_N7.addDrift, ContinuousMap.coe_mk,
    Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hT0,
    min_eq_left (sub_le_sub_right hs.2 a)]
  ring

lemma brownGood_addDrift {a T : ℝ} (haT : a ≤ T) (γ R : ℝ) (w : MoT.HalfPath) :
    MoT.Pf.S24_N7.addDrift γ (T - a).toNNReal w ∈ brownGood 2 a T R ↔
      w ∈ brownGood (2 - γ) a T R := by
  exact forall₂_congr fun s hs => by rw [brownRho_addDrift haT γ R w hs]

lemma integral_tilt_good {a T : ℝ} (haT : a ≤ T) (γ R : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ w, Real.exp (γ * w (T - a).toNNReal - γ ^ 2 * (T - a) / 2) *
      (if w ∈ brownGood 2 a T R then f (brownRho 2 a R w T) else 0) ∂brownLaw) =
      ∫ w in brownGood (2 - γ) a T R, f (brownRho (2 - γ) a R w T) ∂brownLaw := by
  have hm : Measurable (fun w => if w ∈ brownGood 2 a T R then
      f (brownRho 2 a R w T) else 0) :=
    Measurable.ite (measurableSet_brownGood 2 a T R)
      (hf.comp (measurable_brownRho 2 a R T)) measurable_const
  have he := integral_brownian_tilt γ (T - a).toNNReal hm
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr haT)] at he
  rw [he, ← integral_indicator (measurableSet_brownGood (2 - γ) a T R)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    simp only [brownGood_addDrift haT, brownRho_addDrift haT γ R w ⟨haT, le_rfl⟩]
    rfl

end CriticalFK.P57
