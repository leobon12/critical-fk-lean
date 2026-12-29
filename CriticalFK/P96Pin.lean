import CriticalFK.P96Statements
import CriticalFK.P40Reference
import MoT.S03F1
import MoT.S03F2B
import LQGMetric.Papers.LM.L3_4N5

/-! P96. The pinned Neumann field of S04 is the even part of the whole-plane field, shifted by
its average over the circle of radius four. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT MoT.S03F1
open LQGMetric (IsWholePlaneGFF circleAvg)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P96
open CriticalFK.S04

/-- the circle of radius four -/
def circ4 : Measure ℂ := QuantumZipper.circleUnif 0 4

instance : IsProbabilityMeasure circ4 := by unfold circ4; infer_instance

theorem ae_circ4 : ∀ᵐ w ∂circ4, ‖w‖ = 4 := by
  have := QuantumZipper.CircleMV.ae_circleUnif 0 4
  simpa [circ4] using this

theorem pot_circ4 (z : ℂ) : pot kerC circ4 z = -Real.log (max 4 ‖z‖) := by
  have := QuantumZipper.integral_log_norm_sub_circleUnif 0 z (show (0:ℝ) < 4 by norm_num)
  rw [zero_sub, norm_neg] at this
  rw [← this, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [kerC, norm_sub_rev]

theorem max4_pos (z : ℂ) : 0 < max 4 ‖z‖ := lt_max_of_lt_left (by norm_num)

theorem circ4_isPin : IsPin ⊤ circ4 := by
  refine ⟨inferInstance, ⟨4, ae_circ4.mono fun w hw => hw.le⟩,
    Eventually.of_forall fun w => subset_closure (mem_univ w), fun z => ?_, ?_⟩
  · have := (QuantumZipper.CircleMV.integrable_log_norm_sub_circleUnif 0 z 4).neg
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp [kerC, norm_sub_rev]
  · rw [show pot kerC circ4 = fun z => -Real.log (max 4 ‖z‖) from funext pot_circ4]
    exact ((continuous_const.max continuous_norm).log fun z => (max4_pos z).ne').neg

theorem pinKer_circ4 (z w : ℂ) :
    pinKer kerC circ4 z w =
      kerC z w + Real.log (max 4 ‖z‖) + Real.log (max 4 ‖w‖) - Real.log 4 := by
  have h0 : ∫ u, pot kerC circ4 u ∂circ4 = -Real.log 4 := by
    rw [integral_congr_ae (g := fun _ => -Real.log 4)
      (by filter_upwards [ae_circ4] with u hu; rw [pot_circ4, hu, max_self])]
    simp
  unfold pinKer
  rw [h0, pot_circ4, pot_circ4]; ring

theorem averages_circBump4 :
    Averages kerC circ4 fun n => LQGMetric.CircleAvg.circBump n 0 4 := by
  refine ⟨fun n z => LQGMetric.CircleAvg.circBump_nonneg _ _ _ _,
    fun n => LQGMetric.CircleAvg.integral_circBump _ _ _, ⟨6, fun n z hz => ?_⟩, fun R => ?_⟩
  · refine LQGMetric.LM.circBump_eq_zero_of_norm (by norm_num) ?_
    have h2 := MoT.S03F1.scale_le n
    linarith
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).eventually (gt_mem_nhds hε)] with n hn z _
    have h4 : (0:ℝ) < 4 := by norm_num
    have h1 := LQGMetric.CircleAvg.abs_integral_bump_circLog_sub_le h4 n 0 z
    have h2 : potT kerC (LQGMetric.CircleAvg.circBump n 0 4) z = _ :=
      LQGMetric.CircleAvg.logPot_circBump n 0 4 z
    have h3 : LQGMetric.CircleAvg.circLog 0 4 z = Real.log (max 4 ‖z‖) := by
      rw [LQGMetric.CircleAvg.circLog_eq_log_max h4, zero_sub, norm_neg]
    rw [Real.dist_eq, h2, pot_circ4, ← h3]
    have h5 : (2 : ℝ)⁻¹ ^ n / 4 ≤ (2 : ℝ)⁻¹ ^ n := div_le_self (by positivity) (by norm_num)
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (h1.trans h5)) hn
    congr 1; ring

/-- The mean over the circle of radius four is `circleAvg`. -/
theorem mean_circ4 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    (hm : Measurable h) (hh : IsFree ⊤ kerC P h) {X : Ω → ℝ} (hX : IsMean kerC P h circ4 X) :
    X =ᵐ[P] fun ω => circleAvg (h ω) 4 0 := by
  have hW := (free_plane_iff hm).1 hh
  have h1 := hX.lim _ averages_circBump4
  have hs : ∀ n, AEStronglyMeasurable
      (fun ω => h ω (LQGMetric.CircleAvg.circBump n 0 4) - X ω) P := fun n =>
    ((LQGMetric.measurable_distOn_apply _).comp_aemeasurable hh.meas |>.sub
      hX.meas).aestronglyMeasurable
  have h2 : TendstoInMeasure P (fun n ω => h ω (LQGMetric.CircleAvg.circBump n 0 4) - X ω) atTop
      fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hs aestronglyMeasurable_const ?_
    refine h1.congr fun n => ?_
    congr 1; funext ω; simp
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  filter_upwards [h3, LQGMetric.CircleAvg.ae_tendsto_mollAvg hW 0 (show (0:ℝ) < 4 by norm_num)]
    with ω a b
  obtain ⟨c, hc⟩ := b
  rw [LQGMetric.CircleAvg.circleAvg_eq_of_tendsto hc]
  have h4 := hc.comp hns.tendsto_atTop
  have h5 := h4.sub a
  simp only [Function.comp_def, LQGMetric.CircleAvg.mollAvg_eq, sub_sub_cancel, sub_zero] at h5
  exact tendsto_nhds_unique tendsto_const_nhds h5

/-- The plane field, pinned at radius four, and its even part. -/
def T4 (h : PlaneField) : PlaneField := evenFld ⊤ (shift h (-circleAvg h 4 0))

theorem measurable_T4 : Measurable T4 :=
  (measurable_evenFld (U := ⊤) (V := ⊤) MoT.S03F2.top_star le_rfl).comp
    (IGBlueprint.Lib.N25_2.measurable_shiftMap.comp
      (measurable_id.prodMk (LQGMetric.measurable_circleAvg_left 4 0).neg))

/-- **The pinned law.** -/
theorem pinnedLaw_eq : pinnedLaw = S01.wholePlaneLaw.map T4 := by
  have hW := P40.wholePlaneLaw_normalized.1
  have hF : IsFree ⊤ kerC S01.wholePlaneLaw (id : PlaneField → PlaneField) :=
    (free_plane_iff measurable_id).2 hW
  obtain ⟨-, X, hX, hG⟩ := free_pin .plane circ4_isPin hF
  have hG' : IsGauss ⊤ (pinKer kerC circ4) S01.wholePlaneLaw
      fun h : PlaneField => shift h (-circleAvg h 4 0) := by
    refine hG.congr ?_
    filter_upwards [mean_circ4 measurable_id hF hX] with h a
    rw [a]; rfl
  have hE := hG'.even (V := ⊤) MoT.S03F2.top_star le_rfl (MoT.S03F2.ker_pin circ4_isPin)
    fun z w => by
      rw [pinKer_circ4, pinKer_circ4, norm_star, norm_star]
      unfold kerC; rw [← star_sub, norm_star]
  have e : (fun z w => pinKer kerC circ4 z w + pinKer kerC circ4 z (star w)) = pinnedKernel := by
    funext z w
    rw [pinKer_circ4, pinKer_circ4, norm_star]
    unfold pinnedKernel kerH kerC; ring
  rw [e] at hE
  exact hE.map_eq.symm

end CriticalFK.P96
