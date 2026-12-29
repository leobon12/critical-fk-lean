import CriticalFK.P626Boundary
import CriticalFK.P601RootGeometry
import CriticalFK.P607HalfCharts

/-! Positive finite, diffuse boundary length in every rooted disk cell. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P626
open S04 S41 S44 S49
attribute [local irreducible] chg P607.centered

theorem fit_total {h : HField} (H : P467.Fit h) :
    0 < lenM 2 h univ ∧ lenM 2 h univ < ⊤ := by
  rw [P285.lenM_univ]
  exact ⟨(H.2 .left).1.trans_le le_self_add,
    ENNReal.add_lt_top.2 ⟨(H.2 .left).2, (H.2 .right).2⟩⟩

theorem fit_circle {h : HField} (H : P467.Fit h) :
    CircleLength (P470.LM h) (lenM 2 h univ).toReal := by
  apply P91.circleLength_of
  · intro x
    change lenM 2 h {x} = 0
    rw [P467.lenM_two', H.1.atom, mul_zero]
  · intro O hO hne hsub
    change 0 < lenM 2 h O
    rw [P467.lenM_two']
    exact pos_iff_ne_zero.2 (mul_ne_zero P291.unit_ne (H.1.full O hO hne hsub).ne')
  · exact (ENNReal.ofReal_toReal (fit_total H).2.ne).symm

theorem fit_full_circle {h : HField} (H : P467.Fit h)
    (hb : P468.CriticalBoundaryFull2 h) :
    CircleLength (circleLen 2 (chg 2 pWin uncayley h))
      (lenM 2 h univ).toReal := by
  rw [P601.critical_circle_half hb, P601.critical_LM_eq hb.1]
  exact fit_circle H

/-- All marks at once, using full boundary covariance rather than an
intersection of uncountably many almost-everywhere events. -/
theorem fit_centered_circle {h : HField} (H : P467.Fit h)
    (hb : P468.CriticalBoundaryFull2 h) {z r : ℂ}
    (hz : ‖z‖ < 1) (hr : ‖r‖ = 1) :
    CircleLength (circleLen 2 (P607.centered 2
      (chg 2 dWin uncayley h) z r)) (lenM 2 h univ).toReal := by
  obtain ⟨g, hg0, hg1⟩ := P601.exists_point_root hz hr
  have he : (circleLen 2 (chg 2 pWin uncayley (P88.moved 2 g h))).map
      (autMap g) = P470.LM h := by
    rw [P601.critical_circle_half (P468.critical_boundary_full_moved hb g),
      P468.critical_LM_cov hb, P601.critical_LM_eq hb.1]
  have hc := P601.circle_pull g (P625.length_supported _) he (fit_circle H)
  rw [← P601.centered_half h g, hg0, hg1] at hc
  exact hc

theorem fit_rooted_circle {h : HField} (H : P467.Fit h)
    (hb : P468.CriticalBoundaryFull2 h) {w : ℂ} (hw : w ∈ IGBlueprint.H) :
    CircleLength (circleLen 2 (chg 2 pWin (rootH w) h))
      (lenM 2 h univ).toReal := by
  rw [← P607.centered_half 2 h hw]
  exact fit_centered_circle H hb (P88.cayley_lt hw) (by simp)

theorem fit_rooted_perim {h : HField} (H : P467.Fit h)
    (hb : P468.CriticalBoundaryFull2 h) {w : ℂ} (hw : w ∈ IGBlueprint.H) :
    perim 2 (chg 2 pWin (rootH w) h) = lenM 2 h univ := by
  have hc := (fit_rooted_circle H hb hw).2.1
  change circleLen 2 (chg 2 pWin (rootH w) h) univ = _
  rw [hc, ENNReal.ofReal_toReal (fit_total H).2.ne]

theorem cells_G0 (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, cell s x σ = some v → v.duo.1 ∈ P467.G0 := by
  have hn : ∀ᵐ h ∂D2.map P467.nrm, h ∈ P467.G0 :=
    (ae_map_iff P467.measurable_nrm.aemeasurable P467.meas_G0).2
      (P467.ae_G2.mono fun h hh => P467.nrm_mem hh)
  have hcell (s : Side) (σ : List ℕ) (hσ : σ ≠ []) :
      ∀ᵐ x ∂duoLaw, ∀ v, cell s x σ = some v → v.duo.1 ∈ P467.G0 := by
    have hj : P467.Act (σ.length + 1) (s, false, σ) := by
      simp only [P467.Act, Bool.false_eq_true, if_false]
      exact ⟨hσ, Nat.lt_succ_self _⟩
    have hb : ∀ᵐ y ∂P467.LB (s, false, σ), y.1 ∈ P467.G0 :=
      (Measure.quasiMeasurePreserving_fst (ν := (P467.St (s, false, σ)).law)).ae hn
    have ht := (P467.levs c1 c2 (n := σ.length + 1) (Nat.succ_ne_zero _)).transfer hj hb
    filter_upwards [ht, P467.tree_ok c1 c2] with x hx hg v hv
    apply hx v.duo
    have hm := P467.cell_mc hg s hσ
    rw [hv] at hm
    simp only [P467.RR, P467.mv0, Bool.false_eq_true, if_false, ← hm,
      Option.map_some, P467.nd]
  refine (ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_)
  by_cases hσ : σ = []
  · subst σ
    exact ae_of_all _ fun x v hv => by simp [cell] at hv
  · exact hcell s σ hσ

theorem cells_rooted_circle (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, cell s x σ = some v →
      ∀ w ∈ IGBlueprint.H,
        0 < perim 2 (chg 2 pWin (rootH w) v.duo.1) ∧
        perim 2 (chg 2 pWin (rootH w) v.duo.1) < ⊤ ∧
        CircleLength (circleLen 2 (chg 2 pWin (rootH w) v.duo.1))
          (perim 2 (chg 2 pWin (rootH w) v.duo.1)).toReal := by
  filter_upwards [cells_G0 c1 c2, cells_fullBoundary c1 c2] with x hg hb s σ v hv w hw
  have hf := P467.fit (hg s σ v hv)
  have hfull := hb s σ v hv
  rw [fit_rooted_perim hf hfull hw]
  exact ⟨(fit_total hf).1, (fit_total hf).2, fit_rooted_circle hf hfull hw⟩

end CriticalFK.P626

#print axioms CriticalFK.P626.fit_rooted_circle
#print axioms CriticalFK.P626.cells_rooted_circle
