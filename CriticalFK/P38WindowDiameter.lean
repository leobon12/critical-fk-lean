import CriticalFK.P38NodeMeasurable
import CriticalFK.P38LevelGeometry

/-! Diameter is observable in the sigma algebra of open windows. Using
extended diameters first also handles empty and unbounded windows. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38

theorem closure_rational_window (W : Window) :
    closure (S10.rationalPoint '' {n | S10.rationalPoint n ∈ points W}) =
      closure (points W) := by
  apply le_antisymm
  · exact closure_mono (by rintro _ ⟨n, hn, rfl⟩; exact hn)
  · apply closure_minimal _ isClosed_closure
    intro z hz
    apply mem_closure_iff.2
    intro O hO hzO
    obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open
      (hO.inter W.isOpen) ⟨z, hzO, hz⟩
    exact ⟨_, hn.1, ⟨n, hn.2, rfl⟩⟩

theorem window_ediam_eq (W : Window) :
    Metric.ediam (points W) = ⨆ n : ℕ, ⨆ m : ℕ,
      if S10.rationalPoint n ∈ points W ∧ S10.rationalPoint m ∈ points W
      then edist (S10.rationalPoint n) (S10.rationalPoint m) else 0 := by
  rw [← Metric.ediam_closure (points W), ← closure_rational_window W,
    Metric.ediam_closure]
  apply le_antisymm
  · apply Metric.ediam_le
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    apply le_iSup_of_le n
    apply le_iSup_of_le m
    change edist (S10.rationalPoint n) (S10.rationalPoint m) ≤
      if S10.rationalPoint n ∈ points W ∧ S10.rationalPoint m ∈ points W
      then edist (S10.rationalPoint n) (S10.rationalPoint m) else 0
    rw [ite_eq_left (show S10.rationalPoint n ∈ points W ∧
      S10.rationalPoint m ∈ points W from ⟨hn, hm⟩)]
  · refine iSup_le fun n => iSup_le fun m => ?_
    split_ifs with h
    · exact Metric.edist_le_ediam_of_mem ⟨n, h.1, rfl⟩ ⟨m, h.2, rfl⟩
    · exact bot_le

theorem measurable_window_ediam :
    Measurable (fun W : Window => Metric.ediam (points W)) := by
  simp_rw [window_ediam_eq]
  refine Measurable.iSup fun n => Measurable.iSup fun m => ?_
  have hm (j : ℕ) : MeasurableSet {W : Window | S10.rationalPoint j ∈ points W} :=
    (measurable_id.prodMk measurable_const) MoT.S05M2.meas_mem
  exact measurable_const.ite ((hm n).inter (hm m)) measurable_const

theorem measurable_window_diam :
    Measurable (fun W : Window => Metric.diam (points W)) :=
  measurable_window_ediam.ennreal_toReal

theorem measurable_planeNodeWeight
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) (s : List ℕ) :
    Measurable (fun p : ℝ × Fld U => planeNodeWeight U p.1 p.2 s) :=
  measurable_window_diam.comp (measurable_nodeState hF U s).fst

#print axioms measurable_window_diam
#print axioms measurable_planeNodeWeight

end CriticalFK.P38
