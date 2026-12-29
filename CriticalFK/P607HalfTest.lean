import CriticalFK.P607Disk
import CriticalFK.P607HalfCharts
import CriticalFK.P467Nrm
import CriticalFK.P435Area

/-! P607: measurable area observables and their invariance under dilation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S49
attribute [local irreducible] centered pointField

def halfAM (h : HField) : FiniteMeasure ℂ := finiteVersion (S01.criticalChaos h)

theorem measurable_halfAM : Measurable halfAM :=
  P91.measurable_finiteVersion.comp (P47.measurable_criticalChaos hWin)

theorem halfAM_inside (h : HField) : ∀ᵐ z ∂(halfAM h : Measure ℂ), z ∈ H := by
  apply ae_iff.2
  exact le_antisymm ((P468.finiteVersion_le _ _).trans (P47.criticalChaos_local h).1.le) zero_le

def halfTest (F : PField × ℝ → ℝ≥0∞) (b : ℝ) (h : HField) : ℝ≥0∞ :=
  ∫⁻ z, F (centered 2 (chg 2 dWin uncayley h) (S04.cayley z) (-1), b) ∂(halfAM h : Measure ℂ)

theorem measurable_halfTest {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : HField × ℝ => halfTest F q.2 q.1 := by
  exact measurable_finite_integral (measurable_halfAM.comp measurable_fst)
    (f := fun q : (HField × ℝ) × ℂ =>
      F (centered 2 (chg 2 dWin uncayley q.1.1) (S04.cayley q.2) (-1),q.1.2)) (by
  exact hF.comp (((measurable_centered 2).comp
    (((measurable_chg 2 P88.conf_uncayley).comp measurable_fst.fst).prodMk
      ((P88.measurable_cayley.comp measurable_snd).prodMk measurable_const))).prodMk measurable_fst.snd))

theorem rootedTest_half {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) (b : ℝ)
    {h : HField} (hg : P47.CriticalGood h) :
    rootedTest F b (S44.rootedDisk h true) = halfTest F b h := by
  have hs : P47.CriticalGood (MoT.Anc6.ofStrip 2 (MoT.Anc6.toStrip 2 h)) := by
    rwa [S06P9.ofStrip_toStrip]
  have hm := P468.critical_state_area hs
  rw [S06P9.ofStrip_toStrip] at hm
  have he : ((S44.rootedDisk h true).1.2.1 : Measure ℂ) =
      (halfAM h : Measure ℂ).map S04.cayley := by
    change ((diskState 2 (MoT.Anc6.toStrip 2 h)).2.1 : Measure ℂ) = _
    rw [hm, P468.criticalAM, P468.finiteVersion_map _ P88.measurable_cayley]
    rfl
  simp only [rootedTest, S44.rootedDisk, ite_true, norm_neg, norm_one]
  change (∫⁻ z in Metric.ball 0 1, F (centered 2 (S05.unitField 2
    (S44.rootedDisk h true).1) z (-1), b) ∂((S44.rootedDisk h true).1.2.1 : Measure ℂ)) = _
  rw [P468.rootedDisk_unit, ← lintegral_indicator Metric.isOpen_ball.measurableSet, he]
  have mf : Measurable ((Metric.ball (0 : ℂ) 1).indicator fun z =>
      F (centered 2 (chg 2 dWin uncayley h) z (-1), b)) :=
    (hF.comp (((measurable_centered 2).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))).prodMk
      measurable_const)).indicator Metric.isOpen_ball.measurableSet
  rw [lintegral_map mf P88.measurable_cayley]
  exact lintegral_congr_ae ((halfAM_inside h).mono fun z hz =>
    indicator_of_mem (mem_ball_zero_iff.2 (P88.cayley_lt hz)) _)

theorem halfTest_dil {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) (b : ℝ)
    {h : HField} (hg : P47.CriticalGood h) {a : ℝ} (ha : 0 < a) :
    halfTest F b (P467.dl a h) = halfTest F b h := by
  have hc := conf_mul_half ha
  have ho : ConfOnto (mulChart (a : ℂ)) hWin hWin :=
    ⟨hc.diff, hc.maps, hc.inj, by
      change H ⊆ mulChart (a : ℂ) '' H
      rw [P435.dil_onto ha]⟩
  have ma : Measurable (mulChart (a : ℂ)) := measurable_const_mul _
  have hm : (halfAM (P467.dl a h) : Measure ℂ).map (mulChart (a : ℂ)) = halfAM h := by
    rw [halfAM, ← P468.finiteVersion_map _ ma,
      show S01.criticalChaos (P467.dl a h) = S01.criticalChaos (chg 2 hWin (mulChart (a : ℂ)) h) from rfl,
      P468.critical_area_map hg ho]
    rfl
  have mf : Measurable fun z => F
      (centered 2 (chg 2 dWin uncayley h) (S04.cayley z) (-1), b) :=
    hF.comp (((measurable_centered 2).comp (measurable_const.prodMk
      (P88.measurable_cayley.prodMk measurable_const))).prodMk measurable_const)
  unfold halfTest
  conv_rhs => rw [← hm, lintegral_map mf ma]
  apply lintegral_congr_ae
  filter_upwards [halfAM_inside (P467.dl a h)] with z hz
  rw [centered_half 2 _ hz, centered_half 2 _ (hc.maps hz)]
  congr 2
  change chg 2 pWin (rootH z) (chg 2 hWin (mulChart (a : ℂ)) h) = _
  rw [chg_comp 2 hc (P603.conf_rootH hz)]
  exact S03S2.chg_congr' 2 (fun u _ => (rootH_scale ha z u).symm) h

theorem halfTest_nrm {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) (b : ℝ)
    {h : HField} (hg : P47.CriticalGood h) (hn : h ∈ P467.G0) :
    halfTest F b (P467.nrm h) = halfTest F b h := by
  rw [P467.nrm_eq hn]
  exact halfTest_dil hF b hg (P467.md_pos hn)

end CriticalFK.P607
#print axioms CriticalFK.P607.halfTest_nrm
