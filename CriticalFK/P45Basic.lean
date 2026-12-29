import CriticalFK.S31StatementsBrownian

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P45
open S31

lemma measurable_rho (δ a R s : ℝ) : Measurable (fun w => brownRho δ a R w s) :=
  measurable_const.sub (MoT.S04L1.measurable_eval _)

lemma alive_eq (δ a T R : ℝ) (hT : a ≤ T) :
    brownAlive δ a T R =
      (fun w : MoT.HalfPath => MoT.S04L1.lin 1 δ R (-w)) ⁻¹'
        MoT.S04L1.alive (T - a).toNNReal := by
  ext w
  constructor
  · intro h t ht
    have ht' : (t : ℝ) ≤ T - a := by
      have ht' : (t : ℝ) ≤ ((T - a).toNNReal : ℝ) := ht
      simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hT)] using ht'
    have hs := h (a + t) ⟨by linarith [t.coe_nonneg], by linarith⟩
    simpa [brownRho, MoT.S04L1.lin, add_sub_cancel_left, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] using hs
  · intro h s hs
    have ht : (s - a).toNNReal ≤ (T - a).toNNReal :=
      Real.toNNReal_mono (sub_le_sub_right hs.2 a)
    have hh := h (s - a).toNNReal ht
    simp only [MoT.S04L1.lin, ContinuousMap.coe_mk, Real.sqrt_one, one_mul,
      ContinuousMap.neg_apply, Real.coe_toNNReal _ (sub_nonneg.mpr hs.1)] at hh
    dsimp [brownRho]
    linarith

lemma measurableSet_alive (δ a T R : ℝ) : MeasurableSet (brownAlive δ a T R) := by
  by_cases hT : a ≤ T
  · rw [alive_eq δ a T R hT]
    exact (MoT.S04L1.measurableSet_alive _).preimage
      ((MoT.S04L1.measurable_lin_right _ _ _).comp
        (ContinuousMap.measurable_iff_eval.mpr fun t =>
          (MoT.S04L1.measurable_eval t).neg))
  · have h : brownAlive δ a T R = univ := by
      ext w
      simp [brownAlive, Icc_eq_empty_of_lt (lt_of_not_ge hT)]
    rw [h]
    exact MeasurableSet.univ

end CriticalFK.P45
