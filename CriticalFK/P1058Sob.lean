import CriticalFK.P780Disks
import CriticalFK.P601Basic
import CriticalFK.P615Shift
import CriticalFK.P613Labels
import CriticalFK.P625

/-! P1058: the field of the marked disk lies in `H^{-1/8}_loc`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1058
open S49 S04

theorem ae_sob_disk {l : ℝ} (hl : 0 < l) : ∀ᵐ d ∂diskLaw 2 l, NegSobolev (1 / 8) d.1 := by
  obtain ⟨S, -, h, h1⟩ := P780.exists_okSet
  filter_upwards [h1 l hl] with d hd
  exact (h _ hd hl).2

theorem ae_sob {l : ℝ} (hl : 0 < l) : ∀ᵐ h ∂discLaw 2 l, NegSobolev (1 / 8) h := by
  have := P625.standard_diskState
  have : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn _
  have := P625.marked_sfinite l
  have h1 : ∀ᵐ d ∂markedDisk 2 l, NegSobolev (1 / 8) (discOf 2 d) := by
    filter_upwards [P601.marked_lift (ae_sob_disk hl), P607.markedDisk_inside hl] with d hd hz
    exact S15O3.chg_neg 2 (P104.conf_strip.comp (P607.conf_rootMap hz)) (by norm_num) (by norm_num) hd
  have hm := P607.aemeasurable_discOf hl
  unfold discLaw
  rw [Measure.map_congr hm.ae_eq_mk]
  apply MoT.S34J1.ae_map' hm.measurable_mk
  filter_upwards [h1, hm.ae_eq_mk] with d hd he
  rwa [← he]

theorem sob_shift {W : Window} {h : Fld W} (H : NegSobolev (1 / 8) h) (c : ℝ) : NegSobolev (1 / 8) (shift h c) :=
  S15O3.add_cont continuousOn_const (by norm_num) H

theorem charted_shift {h : PField} (H : Charted h) (c : ℝ) : Charted (shift h c) := by
  intro r χ hr hr1 hd hc hi hm he
  have hf : Conf χ (ringWin r) pWin := by
    refine ⟨?_, ?_, ?_⟩
    · rw [P615.points_ringWin]; exact hd
    · rw [P615.points_ringWin]; exact hi.mono subset_union_left
    · rw [P615.points_ringWin, P615.points_ringWin]; exact fun z hz => hm (mem_image_of_mem χ hz)
  rw [P65.chg_shift 2 hf, P615.circleLen_shift hr1, P615.circleLen_shift one_pos,
    Measure.map_smul _ (P613.circle_aemeasurable (P625.length_supported _) (hc.mono subset_union_right)), H r χ hr hr1 hd hc hi hm he]

end CriticalFK.P1058
