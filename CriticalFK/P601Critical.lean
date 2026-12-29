import CriticalFK.P601Geometry
import CriticalFK.P625Law
import CriticalFK.P625Collar
import CriticalFK.P470Fine

/-! P601: the chart identities at the critical parameter. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P601
open S04 S49 P88
attribute [local irreducible] chg

theorem points_p : points pWin = points dWin \ {0} := by
  rw [points_ring]
  ext z
  simp only [ring, mem_setOf_eq, mem_diff, mem_singleton_iff, mem_disk]
  exact ⟨fun h => ⟨h.2, norm_pos_iff.1 h.1⟩, fun h => ⟨norm_pos_iff.2 h.2, h.1⟩⟩

theorem critical_puncture {h : Fld dWin} (H : P47.CriticalGood h) :
    S01.criticalChaos (chg 2 pWin id h) = S01.criticalChaos h := by
  have hf : Conf id pWin dWin := S03S2.conf_incl punctured_le_disk
  have hp : S01.criticalChaos h (points pWin)ᶜ = 0 := by
    rw [points_p, compl_diff]
    exact measure_union_null (H.2.1.2.1 0) (P47.criticalChaos_local h).1
  ext B hB
  calc
    _ = S01.criticalChaos (chg 2 pWin id h) (B ∩ points pWin) :=
      (measure_inter_conull (P47.criticalChaos_local _).1).symm
    _ = S01.criticalChaos h (B ∩ points pWin) := by
      simpa only [image_id] using P468.critical_area_values H hf (B := B ∩ points pWin)
        (hB.inter pWin.isOpen.measurableSet) inter_subset_right
    _ = S01.criticalChaos h B := measure_inter_conull hp

theorem critical_punctured_half {h : HField} (H : P470.Fine h) :
    S01.criticalChaos (chg 2 pWin uncayley h) = P470.AM h := by
  have he : chg 2 pWin id (chg 2 dWin uncayley h) = chg 2 pWin uncayley h := by
    rw [chg_comp 2 conf_uncayley (S03S2.conf_incl punctured_le_disk)]
    rfl
  rw [← he]
  exact critical_puncture H.bulk

theorem critical_circle_half {h : HField} (H : P468.CriticalBoundaryFull2 h) :
    circleLen 2 (chg 2 pWin uncayley h) = P468.criticalLM h := by
  have Hid : P625.Collar 0 id := ⟨⟨le_refl _, zero_lt_one⟩, differentiableOn_id,
    continuousOn_id, injOn_id _, fun _ hz => hz, image_id _⟩
  have he := Hid.length_map H
  rw [chg_id, Measure.map_id] at he
  exact he

theorem critical_LM_eq {h : HField} (H : P468.CriticalBoundaryFull1 h) :
    P468.criticalLM h = P470.LM h := by
  symm
  apply Measure.map_congr
  have h0 : halfLength 2 h {0} = 0 := by
    unfold halfLength boundaryInitial
    rw [ite_eq_left rfl, P468.critical_boundary_puncture H,
      Measure.smul_apply, H.2, smul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  exact P91.bd_ne hx

theorem marked_lift {γ l : ℝ} {P : DiskState → Prop}
    (hP : ∀ᵐ d ∂diskLaw γ l, P d) : ∀ᵐ d ∂markedDisk γ l, P d.1 := by
  let N := toMeasurable (diskLaw γ l) {d | ¬ P d}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : diskLaw γ l N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hP
  have ha : ∀ᵐ d ∂diskLaw γ l, d ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN
  have hb : ∀ᵐ d ∂markedDisk γ l, d.1 ∈ Nᶜ :=
    P607.ae_finite_graph measurable_snd.fst (measurable_fst mN.compl)
      (ha.mono fun d hd => ae_of_all _ fun _ => hd)
  exact hb.mono fun d hd => by
    by_contra hn
    exact hd (subset_toMeasurable _ _ hn)

def CriticalReady (d : DiskState) : Prop :=
  d = diskState 2 d.1 ∧ P470.Fine (P625.halfDisk d) ∧
    P468.CriticalBoundaryFull2 (P625.halfDisk d)

theorem critical_ready {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂diskLaw 2 l, CriticalReady d := by
  have := P625.standard_diskState
  have := P101.shape_prob (γ := 2) (Or.inr rfl)
  apply P131.ae_push ((P101.measurable_state 2).comp (measurable_const.prodMk measurable_id))
  have hb := ae_of_ae_map (P470.measurable_half l).aemeasurable
    (P468.critical_disk_full_boundary hl)
  filter_upwards [P470.fine_ae hl, hb] with ω ha hb
  exact ⟨rfl, ha, hb⟩

theorem critical_chart_state {d : DiskState × ℂ} (H : CriticalReady d.1)
    (hz : ‖d.2‖ < 1) :
    (circleLen 2 (discOf 2 d)).map (rootMap d.2) = (d.1.2.2 : Measure ℂ) ∧
    (S41.area 2 (discOf 2 d)).map (rootMap d.2) = (d.1.2.1 : Measure ℂ) := by
  let g := P607.fromPoint d.2 hz
  have hg : rootMap d.2 = autMap g := (funext (P607.fromPoint_map hz)).symm
  have hf := H.2.1.moved g
  have hb := P468.critical_boundary_full_moved H.2.2 g
  rw [P625.discOf_halfDisk d hz, hg]
  constructor
  · rw [critical_circle_half hb, P468.critical_LM_cov H.2.2]
    have he := P470.state_len H.2.1
    rw [← H.1] at he
    exact (critical_LM_eq H.2.2.1).trans he.symm
  · simp only [S41.area, ite_true]
    change (S01.criticalChaos (chg 2 pWin uncayley (moved 2 g (P625.halfDisk d.1)))).map
      (autMap g) = _
    rw [critical_punctured_half hf, P470.AM_cov H.2.1]
    have he := P470.state_area H.2.1
    rw [← H.1] at he
    exact he.symm

theorem chart_critical {l : ℝ} (hl : 0 < l) :
    AEMeasurable (discOf 2) (markedDisk 2 l) ∧
    ∀ᵐ d ∂markedDisk 2 l, ‖d.2‖ < 1 ∧
      (circleLen 2 (discOf 2 d)).map (rootMap d.2) = (d.1.2.2 : Measure ℂ) ∧
      (S41.area 2 (discOf 2 d)).map (rootMap d.2) = (d.1.2.1 : Measure ℂ) := by
  refine ⟨P607.aemeasurable_discOf hl, ?_⟩
  filter_upwards [marked_lift (critical_ready hl), P607.markedDisk_inside hl] with d hd hz
  exact ⟨hz, critical_chart_state hd hz⟩

#print axioms chart_critical
end CriticalFK.P601
