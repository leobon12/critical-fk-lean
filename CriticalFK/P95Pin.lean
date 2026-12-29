import CriticalFK.P40Reference
import CriticalFK.S04DefsEstimates
import LQGMetric.Papers.CONF.S3D112M4

/-! The pinned Neumann field `S04.pinnedLaw` is the even part of the
whole-plane field minus its circle average of radius four. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P95

/-- The circle law of radius four. -/
def circ4 : Measure ℂ := QuantumZipper.circleUnif 0 4

instance : IsProbabilityMeasure circ4 := by unfold circ4; infer_instance

/-- `log max(4, |z|)`. -/
def lm (z : ℂ) : ℝ := Real.log (max 4 ‖z‖)

lemma continuous_lm : Continuous lm :=
  (continuous_const.max continuous_norm).log fun z =>
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _)).ne'

lemma ae_circ4 : ∀ᵐ w ∂circ4, ‖w‖ = 4 := by
  have := QuantumZipper.CircleMV.ae_circleUnif 0 4
  simpa [circ4] using this

lemma int_circ4 (z : ℂ) : Integrable (kerC z) circ4 := by
  have := (QuantumZipper.CircleMV.integrable_log_norm_sub_circleUnif 0 z 4).neg
  refine this.congr (Eventually.of_forall fun w => ?_)
  simp [kerC, norm_sub_rev]

lemma pot_circ4 (z : ℂ) : pot kerC circ4 z = -lm z := by
  have := QuantumZipper.integral_log_norm_sub_circleUnif 0 z (show (0 : ℝ) < 4 by norm_num)
  rw [zero_sub, norm_neg] at this
  rw [lm, ← this, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [kerC, norm_sub_rev]

lemma circ4_isPin : IsPin ⊤ circ4 := by
  refine ⟨inferInstance, ⟨4, ae_circ4.mono fun w hw => hw.le⟩,
    Eventually.of_forall fun w => subset_closure (mem_univ w), int_circ4, ?_⟩
  rw [show pot kerC circ4 = fun z => -lm z from funext pot_circ4]
  exact continuous_lm.neg

lemma pinKer_circ4 (z w : ℂ) :
    pinKer kerC circ4 z w = kerC z w + lm z + lm w - Real.log 4 := by
  have h0 : ∫ u, pot kerC circ4 u ∂circ4 = -Real.log 4 := by
    rw [integral_congr_ae (g := fun _ => -Real.log 4)
      (by filter_upwards [ae_circ4] with u hu; rw [pot_circ4, lm, hu, max_self])]
    simp
  unfold pinKer
  rw [h0, pot_circ4, pot_circ4]; ring

lemma ker_pin4 : Ker ⊤ (pinKer kerC circ4) := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · rw [pinKer_circ4, pinKer_circ4, kerC_symm]; ring
  · have h1 := (ker_kerC (⊤ : Window)).int φ ψ
    have h2 := (integrable_mul_cont φ continuous_lm).mul_prod (integrable_test ψ)
    have h3 := (integrable_test φ).mul_prod (integrable_mul_cont ψ continuous_lm)
    have h4 := ((integrable_test φ).mul_prod (integrable_test ψ)).const_mul (Real.log 4)
    refine (((h1.add h2).add h3).sub h4).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, pinKer_circ4]
    ring

lemma pin4_star (z w : ℂ) :
    pinKer kerC circ4 (star z) (star w) = pinKer kerC circ4 z w := by
  simp only [pinKer_circ4, kerC, lm, norm_star_sub, norm_star]

lemma averages4 : Averages kerC circ4 fun n => LQGMetric.CircleAvg.circBump n 0 4 := by
  refine ⟨fun n z => LQGMetric.CircleAvg.circBump_nonneg _ _ _ _,
    fun n => LQGMetric.CircleAvg.integral_circBump _ _ _, ⟨6, fun n z hz => ?_⟩, fun R => ?_⟩
  · refine LQGMetric.CONF.circBump_eq_zero_of (by norm_num) fun h => ?_
    have h1 := Metric.cthickening_subset_of_subset _
      (Metric.sphere_subset_closedBall (x := (0 : ℂ)) (ε := 4)) h
    rw [cthickening_closedBall (by positivity) (by norm_num), mem_closedBall_zero_iff] at h1
    have h2 := scale_le n
    linarith
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).eventually (gt_mem_nhds hε)] with n hn z _
    have h1 := LQGMetric.CircleAvg.abs_integral_bump_circLog_sub_le
      (show (0 : ℝ) < 4 by norm_num) n 0 z
    have h2 : potT kerC (LQGMetric.CircleAvg.circBump n 0 4) z = _ :=
      LQGMetric.CircleAvg.logPot_circBump n 0 4 z
    have h3 : LQGMetric.CircleAvg.circLog 0 4 z = lm z := by
      rw [LQGMetric.CircleAvg.circLog_eq_log_max (by norm_num), zero_sub, norm_neg, lm]
    rw [Real.dist_eq, h2, pot_circ4, ← h3]
    have h4 : (2 : ℝ)⁻¹ ^ n / 4 ≤ (2 : ℝ)⁻¹ ^ n := div_le_self (by positivity) (by norm_num)
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (h1.trans h4)) hn
    congr 1; ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The mean of a free field over the circle is `LQGMetric.circleAvg`. -/
lemma mean_eq {h : Ω → PlaneField} (hm : Measurable h) (hh : IsFree ⊤ kerC P h)
    {X : Ω → ℝ} (hX : IsMean kerC P h circ4 X) :
    X =ᵐ[P] fun ω => LQGMetric.circleAvg (h ω) 4 0 := by
  have hW := (free_plane_iff hm).1 hh
  have h1 := hX.lim _ averages4
  have hs : ∀ n, AEStronglyMeasurable
      (fun ω => h ω (LQGMetric.CircleAvg.circBump n 0 4) - X ω) P := fun n =>
    ((measurable_eval _).comp_aemeasurable hh.meas |>.sub hX.meas).aestronglyMeasurable
  have h2 : TendstoInMeasure P (fun n ω => h ω (LQGMetric.CircleAvg.circBump n 0 4) - X ω) atTop
      fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hs aestronglyMeasurable_const ?_
    refine h1.congr fun n => ?_
    congr 1; funext ω; simp
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  filter_upwards [h3, LQGMetric.CircleAvg.ae_tendsto_mollAvg hW 0
    (show (0 : ℝ) < 4 by norm_num)] with ω a b
  obtain ⟨c, hc⟩ := b
  rw [LQGMetric.CircleAvg.circleAvg_eq_of_tendsto hc]
  have h4 := hc.comp hns.tendsto_atTop
  have h5 := h4.sub a
  simp only [Function.comp_def, LQGMetric.CircleAvg.mollAvg_eq, sub_sub_cancel, sub_zero] at h5
  exact tendsto_nhds_unique tendsto_const_nhds h5

/-- The even part of the field pinned at radius four. -/
def fold (h : PlaneField) : PlaneField :=
  evenFld ⊤ (shift h (-LQGMetric.circleAvg h 4 0))

lemma star_top : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) :=
  fun _ _ => mem_univ _

lemma measurable_fold : Measurable fold :=
  (measurable_evenFld star_top le_top).comp
    (Lib.N25_2.measurable_shiftMap.comp
      (measurable_id.prodMk (LQGMetric.measurable_circleAvg_left 4 0).neg))

lemma pinnedKernel_eq : S04.pinnedKernel =
    fun z w => pinKer kerC circ4 z w + pinKer kerC circ4 z (star w) := by
  funext z w
  simp only [pinKer_circ4, S04.pinnedKernel, kerH_eq, lm, norm_star]
  ring

/-- The pinned Neumann law, realized on the normalized whole-plane field. -/
theorem pinnedLaw_eq : S04.pinnedLaw = S01.wholePlaneLaw.map fold := by
  have hh : IsFree ⊤ kerC S01.wholePlaneLaw id :=
    (free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1
  obtain ⟨-, X, hX, hg⟩ := free_pin .plane circ4_isPin hh
  have hg' : IsGauss ⊤ (pinKer kerC circ4) S01.wholePlaneLaw
      fun h => shift h (-LQGMetric.circleAvg h 4 0) := by
    refine hg.congr ?_
    filter_upwards [mean_eq measurable_id hh hX] with h a
    rw [a]; rfl
  have he := hg'.even star_top le_rfl ker_pin4 pin4_star
  rw [S04.pinnedLaw, pinnedKernel_eq]
  exact he.map_eq.symm

end CriticalFK.P95
