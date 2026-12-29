import CriticalFK.P1874Defs
import CriticalFK.P1761Small
import CriticalFK.P1451Law

/-! P1874: `WallsAtScale`: around 10 there are arbitrarily small whole walls, and the auxiliary field keeps its law in every chart. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1874
open I01 P567

theorem walled_shrink {δ t : ℝ} {W : S10.Wall} {side : Bool} {J : S10.AuxiliaryField} (hδ : 5 * t < δ) {U : Window}
    (hU : U.1 ⊆ wide.1) (h : S10.Occurs (S10.walls false J) W ∧ W.Valid ∧ pole ∉ closure (W.side (if side then .left else .right)) ∧
      closure (W.side (if side then .left else .right)) ∪ W.loop.trace ⊆ pt '' points U ∧
      pt '' Metric.closedBall 10 δ ⊆ W.side (if side then .left else .right)) :
    P545.Walled (Metric.closedBall 10 (5 * t)) wide J := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨W, side, h1, h2, h3, h4.trans (image_mono hU), δ - 5 * t, by linarith, fun x hx => (image_mono ?_).trans h5⟩
  exact Metric.closedBall_subset_closedBall' (by linarith [Metric.mem_closedBall.1 hx])

theorem bad_small (h : P1761.SmallWalls) (hh : S10.U6_1h) :
    Tendsto (fun n : ℕ => S10.auxiliaryLaw {J | ¬ P545.Walled (Metric.closedBall 10 (5 * (1 / ((n : ℝ) + 1)))) wide J}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have hanti : Antitone fun n : ℕ => {J | ¬ P545.Walled (Metric.closedBall 10 (5 * (1 / ((n : ℝ) + 1)))) wide J} := by
    intro n m hnm J hJ hw
    refine hJ ?_
    obtain ⟨W, s, h1, h2, h3, h4, δ, hδ, h5⟩ := hw
    exact ⟨W, s, h1, h2, h3, h4, δ, hδ, fun x hx => h5 x (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)) (by norm_num)) hx)⟩
  have h1 := tendsto_measure_iInter_atTop (μ := S10.auxiliaryLaw)
    (fun n : ℕ => (P545.walled_null hh (isCompact_closedBall (10:ℂ) (5 * (1 / ((n : ℝ) + 1)))) wide).compl) hanti ⟨0, measure_ne_top _ _⟩
  have h2 : S10.auxiliaryLaw (⋂ n : ℕ, {J | P545.Walled (Metric.closedBall 10 (5 * (1 / ((n : ℝ) + 1)))) wide J}ᶜ) = 0 := by
    refine measure_mono_null (fun J hJ => ?_) (ae_iff.1 (h 10))
    intro hw
    obtain ⟨W, s, h1, h2, h3, h4, δ, hδ, h5⟩ := hw 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / 5 by positivity)
    refine mem_iInter.1 hJ n (walled_shrink (δ := δ) (by linarith) ?_ ⟨h1, h2, h3, h4, h5 10 rfl⟩)
    exact Metric.ball_subset_ball (by norm_num)
  rw [h2] at h1
  exact h1

theorem walls_at_scale (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hw : S43.WholePlane) (hm : S43.WholePlaneMobius)
    {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) : WallsAtScale x := by
  intro η hη
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have : IsProbabilityMeasure x.law := hx.2.1
  have : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  have hF : Measurable (ordinaryFields x) := P519.fields_measurable x hx
  have hB := P705.BothColours_of hC h9 h6 (P706.WholeWallExhaustion_of h6 hw hm)
  have hac : ((ordinaryFieldLaw x).map (ordinaryFields x)).map Prod.snd ≪ S10.auxiliaryLaw :=
    ((P1451.ordinary_class hC h6.1 hB hx).1.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  obtain ⟨δ, hδ, H⟩ := P348.ac_eps hac hη.ne'
  obtain ⟨n, hn⟩ := ((bad_small (P1761.smallWalls h6 hw hm) h6.2.1).eventually (gt_mem_nhds hδ)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_, fun y hy => ?_⟩
  · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set t : ℝ := 1 / ((n : ℝ) + 1) with ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t by positivity).ne'
  have ha : (wideChart t y).2 ≠ 0 := div_ne_zero hy ht0
  obtain ⟨m1, m2⟩ := P705.affine_field (wideChart t y).1 ha
  set A := toMeasurable S10.auxiliaryLaw {J | ¬ P545.Walled (Metric.closedBall 10 (5 * t)) wide J} with hA
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have h1 := H _ (m1 hAm) (by
    rw [← Measure.map_apply m1 hAm, m2, hA, measure_toMeasurable]; exact hn)
  rw [Measure.map_apply measurable_snd (m1 hAm), Measure.map_apply hF (measurable_snd (m1 hAm))] at h1
  refine (measure_mono fun ω hω => ?_).trans h1.le
  exact subset_toMeasurable S10.auxiliaryLaw {J | ¬ P545.Walled (Metric.closedBall 10 (5 * t)) wide J} hω

end CriticalFK.P1874
#print axioms CriticalFK.P1874.walls_at_scale
