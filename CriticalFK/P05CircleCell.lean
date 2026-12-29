import CriticalFK.P05CircleBrownian
import CriticalFK.P05CircleMoment
import CriticalFK.P05BallotTail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open LQGMetric DFGPS

namespace CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

lemma blockSup_independent_stopped_path (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ)
    (w : ℂ) (t : ℝ≥0) (hρt : 4 * ρ = Real.exp (-(t : ℝ))) :
    IndepFun (blockSup H ρ w 1)
      (fun ω => stopPath t (-radialPath hH w ω)) P := by
  let X := fun ω (i : BlkIdx 1) => circleBlock H ρ w i ω
  let Y := fun ω (u : ℝ≥0) => H (Real.exp (-(min u t : ℝ≥0) : ℝ)) w ω - H 1 w ω
  have hi : IndepFun X Y P := by
    apply nested_circle_processes_independent hh hH
      (fun i : BlkIdx 1 => w + ρ • i.1.2) (fun i => ρ * i.1.1) w (4 * ρ) 1
      (fun u : ℝ≥0 => Real.exp (-(min u t : ℝ≥0) : ℝ))
      (fun i => mul_pos hρ i.r_pos) (by positivity)
    · intro i
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
      have h1 := mul_le_mul_of_nonneg_left i.norm_le hρ.le
      have h2 := mul_le_mul_of_nonneg_left i.r_le hρ.le
      norm_num at h1
      nlinarith
    · intro u
      constructor
      · rw [hρt]
        apply Real.exp_le_exp.2
        exact neg_le_neg (show (min u t : ℝ≥0) ≤ t from min_le_right _ _)
      · apply Real.exp_le_one_iff.2
        exact neg_nonpos.2 (min u t).2
    · norm_num
  have hX : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) _
      (blockSup H ρ w 1) := by
    obtain ⟨v, hv⟩ := exists_dense_seq (BlkIdx 1)
    have he : blockSup H ρ w 1 = fun ω => ⨆ n, |X ω (v n)| := by
      funext ω
      exact SupTail.iSup_eq_iSup_seq (fun ω => (circleBlock_cont hH hρ w 1 ω).abs) hv ω
    rw [he]
    exact Measurable.iSup fun n => continuous_abs.measurable.comp
      ((measurable_pi_apply (v n)).comp (comap_measurable X))
  let Z := fun ω => stopPath t (-radialPath hH w ω)
  have hY : @Measurable Ω C(ℝ≥0, ℝ) (MeasurableSpace.comap Y inferInstance) _ Z := by
    letI : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    exact ((measurable_pi_apply u).comp (comap_measurable Y)).neg
  rw [IndepFun_iff_Indep] at hi ⊢
  exact indep_of_indep_of_le hi hX.comap_le hY.comap_le

/-- The probability estimate used for a first failing space-scale cell. -/
theorem circle_cell_tail (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ w : ℂ,
      ∀ t : ℝ≥0, 0 < t → 4 * ρ = Real.exp (-(t : ℝ)) →
      ∀ L : ℝ, 0 ≤ L → ∀ a : ℝ,
      P {ω | (∀ u ≤ t, H (Real.exp (-(u : ℝ))) w ω - H 1 w ω < L + 2 * u) ∧
        a ≤ H (4 * ρ) w ω - H 1 w ω + blockSup H ρ w 1 ω - 2 * t} ≤
      ENNReal.ofReal (C * Real.exp (L - 3 * a - 2 * t) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
  have := hh.gaussian.isProbabilityMeasure
  obtain ⟨C, hC, hM⟩ := blockSup_exp_moment hh hH hm 1
  refine ⟨C, hC, fun ρ hρ w t ht hρt L hL a => ?_⟩
  have hb : Measurable (fun ω => -radialPath hH w ω) :=
    ContinuousMap.measurable_iff_eval.2 fun u =>
      ((ContinuousMap.measurable_eval u).comp (measurable_radialPath hH hm w)).neg
  have he : {ω | (∀ u ≤ t, H (Real.exp (-(u : ℝ))) w ω - H 1 w ω < L + 2 * u) ∧
        a ≤ H (4 * ρ) w ω - H 1 w ω + blockSup H ρ w 1 ω - 2 * t} =
      {ω | (∀ u ≤ t, 0 < L + 2 * u + (-radialPath hH w ω) u) ∧
        a ≤ -(-radialPath hH w ω) t + blockSup H ρ w 1 ω - 2 * t} := by
    ext ω
    simp only [radialPath, ContinuousMap.neg_apply, ContinuousMap.coe_mk, hρt, neg_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun u hu => ?_, h2⟩ <;>
      have := h1 u hu <;> linarith
  rw [he]
  exact ballot_independent_tail hb (map_neg_radialPath hh hH hm w)
    (blockSup_measurable hH hm hρ w 1) hC (hM ρ hρ w) hL ht a
    (blockSup_independent_stopped_path hh hH hρ w t hρt)

end CriticalFK.P05
