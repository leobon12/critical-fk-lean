import CriticalFK.P626Plan
import CriticalFK.P612InnerRotation

/-! A single good half-plane presentation gives regular length in every
normalized inner chart, including every choice of boundary root. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P720
open S04 S49 ST3 P626
attribute [local irreducible] chg P607.centered

/-- Full half-plane boundary convergence gives actual convergence in the
punctured disk, before any selected boundary-measure fallback is used. -/
theorem boundaryGood_diskP {h : HField} (H : P468.CriticalBoundaryFull2 h) :
    BoundaryGood (P625.diskP h) := by
  have hid : P625.Collar 0 id :=
    ⟨⟨le_refl _, zero_lt_one⟩, differentiableOn_id, continuousOn_id,
      injOn_id _, fun _ hz => hz, image_id _⟩
  have hh := boundaryGood_collar H hid
  rwa [chg_id] at hh

/-- Every centered half-plane chart has genuine convergence and the same
positive finite total length, with a diffuse full-support boundary measure. -/
theorem regular_centered {h : HField} (H : P467.Fit h)
    (hb : P468.CriticalBoundaryFull2 h) {z r : ℂ}
    (hz : ‖z‖ < 1) (hr : ‖r‖ = 1) :
    RegularLength (P607.centered 2 (chg 2 dWin uncayley h) z r) := by
  obtain ⟨g, hg0, hg1⟩ := P601.exists_point_root hz hr
  have hgood : BoundaryGood
      (P607.centered 2 (chg 2 dWin uncayley h) z r) := by
    rw [← hg0, ← hg1, P601.centered_half]
    exact boundaryGood_diskP (P468.critical_boundary_full_moved hb g)
  have hc := fit_centered_circle H hb hz hr
  have hp : perim 2 (P607.centered 2 (chg 2 dWin uncayley h) z r) =
      S41.lenM 2 h univ := by
    change circleLen 2 (P607.centered 2 (chg 2 dWin uncayley h) z r) univ = _
    rw [hc.2.1, ENNReal.ofReal_toReal (fit_total H).2.ne]
  refine ⟨hgood, ?_⟩
  rw [hp]
  exact ⟨(fit_total H).1, (fit_total H).2, hc⟩

/-- Rerooting a good rooted disk by a rotation retains regular length. -/
theorem regular_rooted_rotation {h : HField} (H : P467.Fit h)
    (hb : P468.CriticalBoundaryFull2 h) {w c : ℂ}
    (hw : w ∈ IGBlueprint.H) (hc : ‖c‖ = 1) :
    RegularLength (chg 2 pWin (fun z => c * z)
      (chg 2 pWin (rootH w) h)) := by
  obtain ⟨g, hg0, hg1⟩ := P601.exists_point_root (P88.cayley_lt hw)
    (show ‖(-1 : ℂ)‖ = 1 by simp)
  rw [← P607.centered_half 2 h hw, ← hg0, ← hg1, P601.centered_rotation 2 _ g hc]
  exact regular_centered H hb (P88.autMap_lt g (by simp)) (P88.autMap_circle g hc)

/-- The deterministic all-chart step of P626, with no additional hypotheses. -/
theorem Gap2_of : CriticalFK.P626.Gap2 := by
  intro h L hs hsub h0 hp p b hb
  obtain ⟨k, w, q, a, hw, hk, hfull, ha, he⟩ := hp
  have hinf : pole ∉ L.trace := by
    intro hx
    obtain ⟨z, _, hz⟩ := hsub hx
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨c, hc, hba⟩ := P612.inner_chart_rotation hs hinf h0 ha hb
  rw [P612.inner_field_rotation (p' := p) ha (disk_inside_subset hs hsub) hc hba, he]
  exact regular_rooted_rotation hk hfull hw hc

end CriticalFK.P720

#print axioms CriticalFK.P720.Gap2_of
