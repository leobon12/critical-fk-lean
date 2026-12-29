import CriticalFK.P601BelowArea
import CriticalFK.P601BelowLength

/-! P601: the full marked chart theorem, below and at criticality. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P601
open S04 S49 P88
attribute [local irreducible] chg
attribute [local irreducible] P607.centered P607.pointField

def halfOf (γ : ℝ) (d : DiskState) : HField := chg γ hWin Complex.log d.1

def BelowReady (γ : ℝ) (d : DiskState) : Prop :=
  d = diskState γ d.1 ∧ P104.Fine γ (halfOf γ d) ∧
    ∀ z, qArea γ (halfOf γ d) {z} = 0

theorem below_ready {γ : ℝ} (hγ : Subcritical γ) (l : ℝ) :
    ∀ᵐ d ∂diskLaw γ l, BelowReady γ d := by
  have := P625.standard_diskState
  have := P101.shape_prob (Or.inl hγ)
  apply P131.ae_push ((P101.measurable_state γ).comp (measurable_const.prodMk measurable_id))
  obtain ⟨A, _, hA, _, ha⟩ := P104.exists_fine hγ
  have hmem := P90.sub_mem hγ
  have hd := (S03A5.diffuse_support hmem).1 hWin (diskHalfLaw γ l)
    (P131.disk_loc ⟨hmem.1, hmem.2.le⟩ (measurable_diskField γ l))
  have hn := ae_of_ae_map (measurable_halfSample γ l).aemeasurable hd
  filter_upwards [ha l, hn] with ω hω hn
  exact ⟨rfl, hA _ hω, hn.1⟩

theorem below_mark_inside {γ l : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ d ∂markedDisk γ l, ‖d.2‖ < 1 := by
  have hi : ∀ᵐ d ∂diskLaw γ l, ∀ᵐ z ∂(d.2.1 : Measure ℂ), ‖z‖ < 1 := by
    filter_upwards [below_ready hγ l] with d hd
    have he := P104.state_area hγ hd.2.1
    rw [← hd.1] at he
    rw [he, ae_iff]
    simpa only [Metric.ball, dist_zero_right, Set.compl_setOf] using
      P104.AM_ball γ (MoT.Anc6.ofStrip γ d.1)
  exact P607.ae_finite_graph measurable_snd.fst
    (measurableSet_lt measurable_snd.norm measurable_const) hi

theorem below_discOf_measurable {γ l : ℝ} (hγ : Subcritical γ) :
    AEMeasurable (discOf γ) (markedDisk γ l) := by
  have hm : Measurable fun d : DiskState × ℂ =>
      P607.centered γ (S05.unitField γ d.1) d.2 (-1) :=
    (P607.measurable_centered γ).comp (((P104.measurable_unitField γ).comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_const))
  exact hm.aemeasurable.congr (below_mark_inside hγ |>.mono fun d hd => P607.centered_discOf γ d hd)

theorem discOf_halfOf (γ : ℝ) (d : DiskState × ℂ) (hz : ‖d.2‖ < 1) :
    discOf γ d = chg γ pWin uncayley (moved γ (P607.fromPoint d.2 hz) (halfOf γ d.1)) := by
  unfold moved halfOf
  rw [chg_comp γ S06P9.conf_log (conf_act _),
    chg_comp γ (S06P9.conf_log.comp (conf_act _)) P625.conf_unc_p]
  unfold discOf
  apply S03S2.chg_congr'
  intro z hz'
  change Complex.log (uncayley (rootMap d.2 z)) =
    Complex.log (uncayley (autMap (P607.fromPoint d.2 hz) (S04.cayley (uncayley z))))
  rw [cayley_uncayley (ne_one_of (mem_disk.1 (punctured_le_disk hz'))), P607.fromPoint_map]

theorem below_chart_state {γ : ℝ} (hγ : Subcritical γ) {d : DiskState × ℂ}
    (H : BelowReady γ d.1) (hz : ‖d.2‖ < 1) :
    (circleLen γ (discOf γ d)).map (rootMap d.2) = (d.1.2.2 : Measure ℂ) ∧
    (S41.area γ (discOf γ d)).map (rootMap d.2) = (d.1.2.1 : Measure ℂ) := by
  let g := P607.fromPoint d.2 hz
  have hg : rootMap d.2 = autMap g := (funext (P607.fromPoint_map hz)).symm
  have hf : P104.Fine γ (moved γ g (halfOf γ d.1)) :=
    H.2.1.onto (P90.sub_mem hγ) (P104.act_onto g)
  have hn : ∀ z, qArea γ (moved γ g (halfOf γ d.1)) {z} = 0 :=
    qarea_noatoms_chg (P90.sub_mem hγ) H.2.1.area H.2.2 (conf_act g)
  rw [discOf_halfOf γ d hz, hg]
  constructor
  · rw [below_circle_half hγ hf, P104.LM_cov hγ H.2.1]
    have he := P104.state_len hγ H.2.1
    rw [← H.1] at he
    exact he.symm
  · rw [below_punctured_half hγ hf.area hn, P104.AM_cov hγ H.2.1]
    have he := P104.state_area hγ H.2.1
    rw [← H.1] at he
    exact he.symm

theorem E1_chart_of : CriticalFK.S49.E1_chart := by
  intro γ hγ l hl
  rcases hγ with hγ | rfl
  · refine ⟨below_discOf_measurable hγ, ?_⟩
    filter_upwards [marked_lift (below_ready hγ l), below_mark_inside hγ] with d hd hz
    exact ⟨hz, below_chart_state hγ hd hz⟩
  · exact chart_critical hl

#print axioms E1_chart_of
end CriticalFK.P601
