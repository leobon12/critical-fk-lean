import CriticalFK.P607Observer
import CriticalFK.P607Charts
import CriticalFK.P468RootIntegral

/-! P607: the area-pointed disk integral as a rooted-surface test. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S49
attribute [local irreducible] centered pointField

theorem measurable_finite_graph {X : Type*} [MeasurableSpace X]
    {m : X → FiniteMeasure ℂ} (hm : Measurable m) :
    Measurable fun x => (m x : Measure ℂ).map (Prod.mk x) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have h := measurable_finite_integral hm (measurable_one.indicator hB)
  have he : (fun x => (m x : Measure ℂ).map (Prod.mk x) B) =
      fun x => ∫⁻ z, B.indicator (1 : X × ℂ → ℝ≥0∞) (x,z) ∂(m x : Measure ℂ) := by
    funext x
    rw [Measure.map_apply measurable_prodMk_left hB]
    exact (lintegral_indicator_one (measurable_prodMk_left hB)).symm
  rw [he]
  exact h

theorem ae_finite_graph {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → FiniteMeasure ℂ} (hm : Measurable m) {p : X × ℂ → Prop}
    (hp : MeasurableSet {q | p q}) (h : ∀ᵐ x ∂μ, ∀ᵐ z ∂(m x : Measure ℂ), p (x,z)) :
    ∀ᵐ q ∂μ.bind (fun x => (m x : Measure ℂ).map (Prod.mk x)), p q := by
  rw [ae_iff]
  change (μ.bind fun x => (m x : Measure ℂ).map (Prod.mk x)) {q | p q}ᶜ = 0
  rw [Measure.bind_apply hp.compl (measurable_finite_graph hm).aemeasurable]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with x hx
  rw [Measure.map_apply measurable_prodMk_left hp.compl]
  exact ae_iff.1 hx

theorem disk_area_inside {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂diskLaw 2 l, ∀ᵐ z ∂(d.2.1 : Measure ℂ), ‖z‖ < 1 := by
  filter_upwards [(P430.disk_limit l hl).2.1] with d hd
  rw [ae_iff]
  have h0 := measure_union_null hd.2.2.1 hd.2.2.2.1
  refine measure_mono_null (t := (Metric.closedBall 0 1)ᶜ ∪ boundaryCircle) ?_ h0
  intro z hz
  change ¬ ‖z‖ < 1 at hz
  rcases lt_or_eq_of_le (not_lt.1 hz) with h | h
  · exact Or.inl (fun hm => (not_le_of_gt h) (mem_closedBall_zero_iff.1 hm))
  · exact Or.inr h.symm

theorem markedDisk_inside {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂markedDisk 2 l, ‖d.2‖ < 1 :=
  ae_finite_graph measurable_snd.fst (measurableSet_lt measurable_snd.norm measurable_const)
    (disk_area_inside hl)

theorem centered_discOf (γ : ℝ) (d : DiskState × ℂ) (hz : ‖d.2‖ < 1) :
    centered γ (S05.unitField γ d.1) d.2 (-1) = discOf γ d := by
  rw [centered_rootMap γ _ hz]
  unfold S05.unitField
  rw [chg_comp γ P104.conf_strip (conf_rootMap hz)]
  rfl

theorem aemeasurable_discOf {l : ℝ} (hl : 0 < l) :
    AEMeasurable (discOf 2) (markedDisk 2 l) := by
  have hm : Measurable fun d : DiskState × ℂ => centered 2 (S05.unitField 2 d.1) d.2 (-1) :=
    (measurable_centered 2).comp (((P104.measurable_unitField 2).comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_const))
  exact hm.aemeasurable.congr (markedDisk_inside hl |>.mono fun d hd => centered_discOf 2 d hd)

theorem disc_integral {l : ℝ} (hl : 0 < l) {F : PField × ℝ → ℝ≥0∞}
    (hF : Measurable F) (b : ℝ) :
    ∫⁻ h, F (h,b) ∂discLaw 2 l = ∫⁻ d, rootedTest F b (d,-1) ∂diskLaw 2 l := by
  have mF : Measurable fun d : DiskState × ℂ => F (centered 2 (S05.unitField 2 d.1) d.2 (-1), b) :=
    hF.comp (((measurable_centered 2).comp
      (((P104.measurable_unitField 2).comp measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const))).prodMk measurable_const)
  have mf : Measurable (fun h : PField => F (h,b)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  rw [discLaw, lintegral_map' mf.aemeasurable (aemeasurable_discOf hl)]
  calc
    _ = ∫⁻ d, F (centered 2 (S05.unitField 2 d.1) d.2 (-1), b) ∂markedDisk 2 l :=
      lintegral_congr_ae (markedDisk_inside hl |>.mono fun d hd => by
        dsimp only
        rw [centered_discOf 2 d hd])
    _ = ∫⁻ d, ∫⁻ z, F (centered 2 (S05.unitField 2 d) z (-1), b) ∂(d.2.1 : Measure ℂ) ∂diskLaw 2 l := by
      rw [markedDisk, Measure.lintegral_bind (measurable_finite_graph (m := fun d : DiskState => d.2.1)
        measurable_snd.fst).aemeasurable mF.aemeasurable]
      exact lintegral_congr fun d => lintegral_map mF measurable_prodMk_left
    _ = _ := by
      refine lintegral_congr_ae (disk_area_inside hl |>.mono fun d hd => ?_)
      simp only [rootedTest, norm_neg, norm_one, ite_true]
      rw [Measure.restrict_eq_self_of_ae_mem (by simpa only [mem_ball_zero_iff] using hd)]

theorem rootedTest_J (h : S44.Q15_roots) {p : ℝ × ℝ} (hp : p ∈ F04.positiveQuadrant)
    {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) (b : ℝ) :
    ∫⁻ d, rootedTest F b (S44.rootedDisk (S41.markedField 2 d) true) ∂S05.J 2 p =
      ∫⁻ d, rootedTest F b d ∂S05.K 2 (p.1 + p.2) :=
  h.2 p hp true _ ((measurable_rootedTest hF).comp (measurable_id.prodMk measurable_const))
    (rootedTest_invariant hF b)

end CriticalFK.P607
#print axioms CriticalFK.P607.disc_integral
#print axioms CriticalFK.P607.rootedTest_J
