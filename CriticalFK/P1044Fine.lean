import CriticalFK.P470Corr
import CriticalFK.P470Kern
import CriticalFK.P231Intrinsic
import CriticalFK.P110Mark

/-! P1044, part 1: a disk with a fine boundary field has its intrinsic boundary measure, and fineness gives a mark-invariant test. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1044
open S05
open S04 (DiskAut autMap diskState automorphismLaw)
open MoT.Anc6 (ofStrip)
open P470 (Fine LM)

theorem chart_boundary (g : DiskAut) (f : S04.StripField) :
    S04.diskChartBoundary 2 (S04.autField 2 g (unitField 2 (diskState 2 f))) = LM (P88.moved 2 g (ofStrip 2 f)) := by
  have e : S04.autField 2 g (unitField 2 (diskState 2 f)) = chg 2 dWin S04.uncayley (P88.moved 2 g (ofStrip 2 f)) := by
    rw [P470.unit_moved, P100.unit_read]; rfl
  have e2 : chg 2 hWin S04.cayley (chg 2 dWin S04.uncayley (P88.moved 2 g (ofStrip 2 f))) = P88.moved 2 g (ofStrip 2 f) := by
    rw [chg_comp 2 P88.conf_uncayley P88.conf_cayley]
    refine (S03S2.chg_congr' (V := hWin) 2 (f := S04.uncayley ∘ S04.cayley) (g := id) (fun w hw => ?_) _).trans (chg_id 2 _)
    have h0 : 0 < w.im := hw
    exact P88.uncayley_cayley h0.le
  unfold S04.diskChartBoundary
  rw [e, e2]
  refine Measure.map_congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) (P110.half_zero le_rfl (P88.moved 2 g (ofStrip 2 f)))
  by_contra hx0
  exact hx (P91.bd_ne hx0).symm

theorem reconstructed {f : S04.StripField} (H : Fine (ofStrip 2 f)) (g : DiskAut) :
    S04.reconstructedBoundary 2 g (unitField 2 (diskState 2 f)) = LM (ofStrip 2 f) := by
  unfold S04.reconstructedBoundary
  rw [chart_boundary]
  exact H.rim.cov g

/-- **A fine disk is intrinsic**, whatever its chart. -/
theorem fine_intr {f : S04.StripField} (H : Fine (ofStrip 2 f)) : P231.Intr (diskState 2 f) := by
  obtain ⟨h1, h2⟩ := P88.value_eq (γ := 2) (h := unitField 2 (diskState 2 f)) (ae_of_all _ (reconstructed H))
  have hs := P470.state_len H
  refine ⟨⟨h1, ?_, ?_⟩, h2.trans hs.symm⟩
  · rw [h2, ← hs]; infer_instance
  · rw [h2]; exact H.circ.2.1

end CriticalFK.P1044
