import CriticalFK.S01StatementsCylinder
import MoT.S04L2

/-! Measurability and finite lifetimes for the killed Brownian path in S01. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.F12
open S04L2

def downwardPath (a K : ℝ) (b : MoT.HalfPath) : MoT.HalfPath := drP 1 K (-a, b)

theorem downwardPath_apply (a K : ℝ) (b : MoT.HalfPath) (t : ℝ≥0) :
    downwardPath a K b t = K + b t - a * t := by
  simp [downwardPath, drP, sub_eq_add_neg]

theorem measurable_downwardPath (a K : ℝ) : Measurable (downwardPath a K) :=
  measurable_drP 1 K (-a)

theorem measurableSet_hits (a K : ℝ) :
    MeasurableSet {b : MoT.HalfPath | ∃ t : ℝ≥0, downwardPath a K b t = 0} := by
  have he : {b : MoT.HalfPath | ∃ t : ℝ≥0, downwardPath a K b t = 0} =
      (fun b t => downwardPath a K b t) ⁻¹' QuantumZipper.Williams.zeroSet := by
    ext b
    exact (QuantumZipper.Williams.mem_zeroSet_iff (downwardPath a K b).continuous).symm
  rw [he]
  exact QuantumZipper.Williams.measurableSet_zeroSet.preimage
    (measurable_pi_iff.2 fun t => (ContinuousMap.measurable_eval t).comp (measurable_downwardPath a K))

theorem killingTime_eq_hit {a K : ℝ} {b : MoT.HalfPath}
    (hh : ∃ t : ℝ≥0, downwardPath a K b t = 0) :
    S01.killingTime a K b = (Lev.hitZero (downwardPath a K b) : ℝ≥0∞) := by
  have ht : downwardPath a K b (Lev.hitZero (downwardPath a K b)) = 0 :=
    QuantumZipper.Williams.hitLevel_mem (downwardPath a K b).continuous hh
  apply le_antisymm
  · exact iInf_le_of_le
      ⟨Lev.hitZero (downwardPath a K b), by
        rw [← downwardPath_apply]
        exact ht⟩ le_rfl
  · apply le_iInf
    intro t
    have hmem : (t : ℝ≥0) ∈ {u | downwardPath a K b u = 0} := by
      change downwardPath a K b t.val = 0
      rw [downwardPath_apply]
      exact t.property
    exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hmem)

theorem killingTime_eq (a K : ℝ) (b : MoT.HalfPath) :
    S01.killingTime a K b =
      if ∃ t : ℝ≥0, downwardPath a K b t = 0 then
        (Lev.hitZero (downwardPath a K b) : ℝ≥0∞) else ⊤ := by
  classical
  split_ifs with hh
  · exact killingTime_eq_hit hh
  · apply le_antisymm le_top
    apply le_iInf
    intro t
    exact False.elim (hh ⟨t.val, by simpa only [downwardPath_apply] using t.property⟩)

theorem measurable_killingTime (a K : ℝ) : Measurable (S01.killingTime a K) := by
  change Measurable (fun b => S01.killingTime a K b)
  simp_rw [killingTime_eq]
  exact Measurable.ite (measurableSet_hits a K)
    ((measurable_hitZero.comp (measurable_downwardPath a K)).coe_nnreal_ennreal) measurable_const

theorem measurable_reversedKilled (a K T : ℝ) : Measurable (S01.reversedKilled a K T) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  change Measurable fun b : MoT.HalfPath => K + b ((S01.killingTime a K b).toReal - s).toNNReal -
    a * ((S01.killingTime a K b).toReal - s)
  have ht := ((measurable_killingTime a K).ennreal_toReal.sub_const (s : ℝ))
  exact (measurable_const.add (MoT.measurable_eval_path.comp
    (measurable_id.prodMk ht.real_toNNReal))).sub (measurable_const.mul ht)

def horizon (T : ℝ) (b : MoT.HalfPath) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun s => b s.val.toNNReal, by fun_prop⟩

theorem continuous_horizon (T : ℝ) : Continuous (horizon T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : MoT.HalfPath × Icc (0 : ℝ) T => p.1 p.2.val.toNNReal
  fun_prop

theorem measurable_radialPath (a T : ℝ) : Measurable (S01.radialPath a T) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro s
  exact (MoT.measurable_condPos 1 a).comp (measurable_id.prodMk measurable_const)

theorem ae_finite_killingTime {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    ∀ᵐ b ∂MoT.wiener, S01.killingTime a K b < ⊤ := by
  rw [S04L1.wiener_eq]
  filter_upwards [ae_exists_zero (v := 1) zero_lt_one hK, ae_zero] with b ⟨t, ht⟩ hb
  have h0 : 0 ≤ downwardPath a K b 0 := by simp [downwardPath_apply, hb, hK.le]
  have h1 : downwardPath a K b t ≤ 0 := by
    rw [downwardPath_apply]
    simp only [Real.sqrt_one, one_mul] at ht
    nlinarith [mul_nonneg ha t.coe_nonneg]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t)
    (downwardPath a K b).continuous.continuousOn ⟨h1, h0⟩
  rw [killingTime_eq_hit ⟨s, hs⟩]
  exact ENNReal.coe_lt_top

end CriticalFK.F12
