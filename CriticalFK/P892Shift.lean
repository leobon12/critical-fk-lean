import CriticalFK.P721Plan
import CriticalFK.P615Len

/-! Constant-shift invariance of the actual welded atlas. All measures
are pushed forward using measurability on their supporting edges only. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P892
open S49 ST3 P626 P721

theorem flat_aemeasurable {h : PField} {D A : Set ℂ}
    (v : FlatSide h D A) :
    AEMeasurable (fun x : ℝ => v.f x)
      (S04.boundaryCritical v.W v.I (chg 2 v.W v.f h)) := by
  apply P625.aem_supported v.edge.1.measurableSet (v.good.spec v.edge.1).1
  exact v.cont.comp Complex.continuous_ofReal.continuousOn
    (fun x hx => Or.inr ⟨x, hx, rfl⟩)

/-- The same geometric chart after adding a constant to the field. -/
def addConstant {h : PField} {D A : Set ℂ}
    (v : FlatSide h D A) (c : ℝ) : FlatSide (shift h c) D A where
  W := v.W
  I := v.I
  edge := v.edge
  f := v.f
  conf := v.conf
  maps := v.maps
  cont := v.cont
  inj := v.inj
  image := v.image
  good := by
    rw [P65.chg_shift 2 v.conf]
    exact (P291.cg_add v.edge v.good (w := fun _ => c) continuousOn_const).1

theorem addConstant_length {h : PField} {D A : Set ℂ}
    (v : FlatSide h D A) (c : ℝ) :
    (addConstant v c).length = ENNReal.ofReal (Real.exp c) • v.length := by
  change ENNReal.ofReal (S04.boundaryScale 2) •
    (S04.boundaryCritical v.W v.I (chg 2 v.W v.f (shift h c))).map
      (fun x : ℝ => v.f x) = _
  rw [P65.chg_shift 2 v.conf, P615.critical_shift v.edge,
    Measure.map_smul _ (flat_aemeasurable v), smul_comm]
  rfl

theorem weldArc_addConstant {h : PField} {L : Loop} {A : Set ℂ}
    (H : WeldArc h L A) (c : ℝ) : WeldArc (shift h c) L A := by
  rcases H with he | ⟨hA, u, v, huv⟩
  · exact Or.inl he
  · refine Or.inr ⟨hA, addConstant u c, addConstant v c, ?_⟩
    rw [addConstant_length, addConstant_length, huv]

theorem regularLength_addConstant {r : ℝ} (hr : r < 1)
    {h : Fld (ringWin r)} (H : RegularLength h) (c : ℝ) :
    RegularLength (shift h c) := by
  have he := boundaryGood_add hr H.1 (w := fun _ => c) continuousOn_const
  have hw := circleLength_weight H.2.2.2 (w := fun _ => c) continuousOn_const
  refine ⟨he.1, ?_⟩
  change 0 < circleLen 2 (shift h c) univ ∧
    circleLen 2 (shift h c) univ < ⊤ ∧
    S04.CircleLength (circleLen 2 (shift h c))
      (circleLen 2 (shift h c) univ).toReal
  have heq : circleLen 2 (shift h c) =
      (circleLen 2 h).withDensity (fun _ => ENNReal.ofReal (Real.exp c)) := he.2
  rw [heq]
  exact hw.2

theorem regularLength_shift_iff {r : ℝ} (hr : r < 1)
    (h : Fld (ringWin r)) (c : ℝ) :
    RegularLength (shift h c) ↔ RegularLength h := by
  constructor
  · intro H
    simpa only [P615.shift_back] using regularLength_addConstant hr H (-c)
  · exact fun H => regularLength_addConstant hr H c

/-- Constant shifts preserve the same countable family of patches and
the same exceptional set, for every eligible inner chart at once. -/
theorem atlas_addConstant {h : PField} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (H : HasAtlas h L) (c : ℝ) : HasAtlas (shift h c) L := by
  obtain ⟨A, hA, hcover⟩ := H
  refine ⟨A, fun j => weldArc_addConstant (hA j) c, ?_⟩
  intro p b hb Hc
  have hc : Conf b pWin pWin := ringChart_conf hb (disk_inside_subset hs hsub)
  have he := P65.chg_shift 2 hc h c
  rw [he] at Hc ⊢
  have H0 := (regularLength_shift_iff zero_lt_one (chg 2 pWin b h) c).1 Hc
  have hn := hcover p b hb H0
  have mb := P625.aem_supported P88.meas_circle H0.2.2.2.1
    (hb.cont.mono subset_union_right)
  rw [P615.circleLen_shift zero_lt_one, Measure.map_smul _ mb,
    Measure.smul_apply, hn, smul_zero]

theorem atlas_shift_iff {h : PField} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (c : ℝ) :
    HasAtlas (shift h c) L ↔ HasAtlas h L := by
  constructor
  · intro H
    simpa only [P615.shift_back] using atlas_addConstant hs hsub H (-c)
  · exact fun H => atlas_addConstant hs hsub H c

end CriticalFK.P892

#print axioms CriticalFK.P892.addConstant_length
#print axioms CriticalFK.P892.atlas_shift_iff
