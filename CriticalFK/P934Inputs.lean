import CriticalFK.P934Tools
import CriticalFK.P934Area
import CriticalFK.P602Final
import CriticalFK.P601
import CriticalFK.P785
import CriticalFK.P791Good
import CriticalFK.P850Spun

/-! P934, 3: what holds for almost every sample, and the four tight random variables. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P934
open MoT MoT.S03F1 MoT.S03S2 CriticalFK.S49 P616

/-! ## The sphere -/

theorem shape_mp : MeasurePreserving (fun p : Paths × PlaneField => ((p.1.1, p.1.2, p.2) : S01.ShapeSample)) (pathLaw.prod gauss) S01.shapeLaw :=
  measurePreserving_prodAssoc S01.vectorWiener S01.vectorWiener S01.lateralLaw

theorem base_meas : Measurable base :=
  (P47.measurable_chargedCylinder 2).comp ((P47.measurable_cylinderShape 0).comp shape_mp.measurable)

theorem base_good : ∀ᵐ p ∂pathLaw.prod gauss, P47.CriticalGood (base p) :=
  shape_mp.quasiMeasurePreserving.ae P791.shape_good

theorem base_fin : ∀ᵐ p ∂pathLaw.prod gauss, S01.criticalChaos (base p) univ < ⊤ := by
  obtain ⟨h1, -, -, h2, -⟩ := P602.E1_twoEnded_of
  have h3 : ∀ᵐ p ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod S01.shapeLaw, 0 < mass 2 (twoEndedAt p) ∧ mass 2 (twoEndedAt p) < ⊤ :=
    ae_of_ae_map h1 h2
  have : NeBot (ae ((2 : ℝ≥0∞) • (volume : Measure ℝ))) := ae_neBot.2 fun h => by
    have := congrArg (fun μ : Measure ℝ => μ univ) h
    simp at this
  obtain ⟨H, hH⟩ := (Measure.ae_ae_of_ae_prod h3).exists
  filter_upwards [shape_mp.quasiMeasurePreserving.ae hH] with p hp
  have h4 := hp.2
  unfold S49.mass at h4
  rw [area_eq, two_area, Measure.smul_apply, smul_eq_mul] at h4
  by_contra hn
  rw [not_lt, top_le_iff] at hn
  rw [hn, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at h4
  exact lt_irrefl _ h4

/-- The sphere has little area far from the maximum. -/
theorem far_small {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ N : ℕ, (pathLaw.prod gauss) {p | θ ≤ S01.criticalChaos (base p) (far N)} ≤ η := by
  have anti : Antitone fun n : ℕ => far n := fun n k h z (hz : Real.exp k ≤ ‖z‖) =>
    (Real.exp_le_exp.2 (Nat.cast_le.2 h)).trans hz
  obtain ⟨N, hN⟩ := tight_set (μ := pathLaw.prod gauss) (A := fun n : ℕ => {p | θ ≤ S01.criticalChaos (base p) (far n)})
    (fun n => (measurableSet_le measurable_const ((Measure.measurable_coe (far_meas n)).comp
      ((P47.measurable_criticalChaos _).comp base_meas))).nullMeasurableSet)
    (fun n k h p (hp : θ ≤ _) => hp.trans (measure_mono (anti h)))
    (base_fin.mono fun p hp => by
      have h1 := tendsto_measure_iInter_atTop (μ := S01.criticalChaos (base p)) (fun n : ℕ => (far_meas n).nullMeasurableSet) anti
        ⟨0, ((measure_mono (subset_univ _)).trans_lt hp).ne⟩
      have h0 : ⋂ n : ℕ, far n = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        have h2 : Real.exp n ≤ ‖z‖ := mem_iInter.1 hz n
        linarith [Real.add_one_le_exp (n : ℝ)]
      rw [h0, measure_empty] at h1
      obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hθ)).exists
      exact ⟨n, not_le.2 hn⟩) hη
  exact ⟨N, hN N le_rfl⟩

/-! ## The lateral field of the disk -/

theorem fine_ae : ∀ᵐ q ∂latLaw, Fine q.2 := Measure.quasiMeasurePreserving_snd.ae ae_fine

theorem good_ae : ∀ᵐ q ∂latLaw, P47.CriticalGood (latSum q) := by
  have h1 : ∀ᵐ ω ∂S01.vectorWiener.prod (S01.vectorWiener.prod S01.lateralLaw),
      P47.CriticalGood (S01.chargedCylinder 2 (S01.lateralField ω)) := P47.lateral_criticalGood P94.E2_1_proved
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod hw).exists
  have h2 : ∀ᵐ Y ∂gauss, P47.CriticalGood (restrictField deletedPlane Y) := hv.mono fun Y hY => by
    have cl : ContinuousOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) := continuousOn_const.mul P52.continuousOn_lognorm
    have h3 := P47.criticalGood_add hY cl
    have e : S01.chargedCylinder 2 (S01.lateralField (w, v, Y)) + regular deletedPlane (fun z : ℂ => 2 * Real.log ‖z‖) =
        restrictField deletedPlane Y := by
      unfold S01.chargedCylinder S01.lateralField
      exact sub_add_cancel _ _
    rwa [e] at h3
  have h4 : ∀ᵐ q ∂latLaw, P47.CriticalGood (restrictField deletedPlane q.1) := (Measure.quasiMeasurePreserving_fst (μ := gauss)).ae h2
  filter_upwards [h4, fine_ae] with q hq hf
  exact lat_good hq hf

theorem perim_ae : ∀ᵐ q ∂latLaw, 0 < (perim 2 (latSum q)).toReal := by
  have h : ∀ᵐ G ∂latLaw.map latSum, 0 < perim 2 G ∧ perim 2 G < ⊤ := by
    rw [halfLat_eq]; exact P785.perim_good.mono fun G hG => ⟨hG.1, hG.2.1⟩
  exact (ae_of_ae_map latSum_meas h).mono fun q hq => ENNReal.toReal_pos hq.1.ne' hq.2.ne

theorem perim_meas : AEMeasurable (fun q => (perim 2 (latSum q)).toReal) latLaw :=
  (((Measure.measurable_coe MeasurableSet.univ).comp P601.measurable_circleLen).ennreal_toReal).comp_aemeasurable latSum_meas

/-- By the area law the collar has finite area. -/
theorem col_ae (hp : E1_polar) : ∀ᵐ q ∂latLaw, S01.criticalChaos (latSum q) col < ⊤ := by
  have h1 := (P850.area_law one_pos P601.E1_chart_of P601.E1_marks_of).2.1
  rw [(hp 1 one_pos).2] at h1
  have h2 := ae_of_ae_map (hp 1 one_pos).1 ((Measure.ae_ennreal_smul_measure_iff (by norm_num)).1 h1)
  rw [← toPolar_mp.2] at h2
  refine ae_lat ?_
  filter_upwards [ae_of_ae_map toPolar_mp.1 h2, lat_ae good_ae, path_ae ae_up] with x h3 h4 h5
  exact col_fin h5 h4 h3.2

theorem col_measurable : AEMeasurable (fun q => (S01.criticalChaos (latSum q) col).toReal) latLaw :=
  (((Measure.measurable_coe col_meas).comp (P47.measurable_criticalChaos pWin)).ennreal_toReal).comp_aemeasurable latSum_meas

/-- A bound of the harmonic part on `‖u‖ ≤ e^{-1}`. -/
theorem harm_bound : ∃ f : (Mode → ℝ) → ℝ, Measurable f ∧ ∀ a, Fine a → ∀ u : ℂ, ‖u‖ ≤ Real.exp (-1) → harm a u ≤ f a := by
  obtain ⟨k, hk⟩ := exists_rad (r := Real.exp (-1)) (by rw [Real.exp_lt_one_iff]; norm_num)
  refine ⟨fun a => (∑' i : Mode, ENNReal.ofReal (|a i| * rad k ^ (i.1 + 1))).toReal, ?_, fun a ha u hu => ?_⟩
  · exact (Measurable.ennreal_tsum fun i => (((measurable_pi_apply i).abs).mul_const _).ennreal_ofReal).ennreal_toReal
  · have h0 : ∀ i : Mode, 0 ≤ |a i| * rad k ^ (i.1 + 1) := fun i => mul_nonneg (abs_nonneg _) (pow_nonneg (rad_mem k).1 _)
    show harm a u ≤ (∑' i : Mode, ENNReal.ofReal (|a i| * rad k ^ (i.1 + 1))).toReal
    rw [← ENNReal.ofReal_tsum_of_nonneg h0 (ha k), ENNReal.toReal_ofReal (tsum_nonneg h0)]
    exact (le_abs_self _).trans (ha.abs_le (hu.trans hk))

end CriticalFK.P934
