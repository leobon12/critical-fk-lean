import CriticalFK.P766JBase
import CriticalFK.P470Exc
import CriticalFK.P475Fresh
import CriticalFK.P474Nondegenerate
import CriticalFK.P981Samples

/-! P1030, part 1: almost surely the exploration of every negative child, towards the target which `P933.childDisk` prescribes, is regular.
The field in the child is fresh by `S44.Q13_fresh`; marks and label are functions of the readout of the parent. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1030
open S05 S07 P933
open S44 (levelLaw geo critLaw signedSample GoodMarks chordField)
open P470 (Ends)
open P100 (Fine2)

/-- What is used of a geometry. -/
def Reg (g : Geometry) : Prop := Fine2 g ∧ Ends g

theorem ae_reg (h : S44.P5_3) : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), Reg (S44.crit k) := by
  have h1 : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), Fine2 (S44.crit k) :=
    ae_of_ae_map S44.measurable_crit.aemeasurable (P474.fine_of_cutting h)
  filter_upwards [h1, (S44.crit_spec (P474.critMap_exists_of h)).2.2] with k a b
  exact ⟨a, P470.ends_tour b⟩

/-- `P470.ae_chord` for any constant, read as a property of the geometry. -/
theorem ae_geo (H : S44.Q13_transport) (h : S44.P5_3) (c : ℝ) {T : Type} [MeasurableSpace T] {ν : Measure T}
    [SFinite ν] {x y : T → ℂ} (hx : Measurable x) (hy : Measurable y) :
    ∀ᵐ q ∂ν.prod (levelLaw c), GoodMarks (x q.1) (y q.1) → Reg (geo c (x q.1) (y q.1) q.2) := by
  let N := toMeasurable (gffLaw hWin (fun _ => 0)) {k | ¬ Reg (S44.crit k)}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : gffLaw hWin (fun _ => 0) N = 0 := by rw [measure_toMeasurable]; exact ae_reg h
  have hS : MeasurableSet {q : T × Fld dWin | GoodMarks (x q.1) (y q.1)} :=
    ((measurable_const (a := c)).prodMk ((hx.comp measurable_fst).prodMk (hy.comp measurable_fst)) :
      Measurable fun q : T × Fld dWin => (c, x q.1, y q.1)) P231.measurableSet_marks
  let r : {q : T × Fld dWin | GoodMarks (x q.1) (y q.1)} → Fld dWin × P231.MarkSp :=
    fun q => (q.1.2, ⟨(c, x q.1.1, y q.1.1), q.2⟩)
  have hr : Measurable r := measurable_subtype_coe.snd.prodMk (Measurable.subtype_mk
    (measurable_const.prodMk ((hx.comp measurable_subtype_coe.fst).prodMk (hy.comp measurable_subtype_coe.fst))))
  let B : Set {q : T × Fld dWin | GoodMarks (x q.1) (y q.1)} := (fun q => chordField c (x q.1.1) (y q.1.1) q.1.2) ⁻¹' N
  have hB : MeasurableSet B := (P231.measurable_chordFam.comp hr) hN
  have hB' : MeasurableSet (Subtype.val '' B) := hS.subtype_image hB
  have h0 : (ν.prod (levelLaw c)) (Subtype.val '' B) = 0 := by
    have := P475.level_prob c
    rw [Measure.measure_prod_null hB']
    refine ae_of_all _ fun t => ?_
    by_cases hg : GoodMarks (x t) (y t)
    · have h3 : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), k ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
      obtain ⟨m, e⟩ := H.2.1 c (x t) (y t) hg
      rw [← e] at h3
      refine measure_eq_zero_iff_ae_notMem.2 ((ae_of_ae_map m.aemeasurable h3).mono fun J hJ => ?_)
      rintro ⟨q, hq, e2⟩
      refine hJ ?_
      have h4 : chordField c (x q.1.1) (y q.1.1) q.1.2 ∈ N := hq
      rw [e2] at h4; exact h4
    · have : Prod.mk t ⁻¹' (Subtype.val '' B) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro J ⟨q, -, e2⟩
        have := q.2
        rw [e2] at this
        exact hg this
      show levelLaw c (Prod.mk t ⁻¹' _) = 0
      rw [this]; exact measure_empty
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq hg
  rw [show geo c (x q.1) (y q.1) q.2 = S44.crit (chordField c (x q.1) (y q.1) q.2) from S44.geometry_eq _ _ _ _ hg]
  by_contra hn
  exact hq ⟨⟨q, hg⟩, subset_toMeasurable _ _ hn, rfl⟩

/-- The parent. -/
theorem ae_parent (H : S44.Q13_transport) (h : S44.P5_3) {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, P112.Marks w.1 ∧ Reg (inputGeometry c w) := by
  have := P474.marked_prob hz
  have h1 := ae_geo H h c (ν := J 2 z) (x := fun d : MarkedD => d.1.2) (y := fun d : MarkedD => d.2)
    measurable_fst.snd measurable_snd
  filter_upwards [h1, P474.signed_good H h hz c] with w a b
  exact ⟨b.1, a b.1⟩

theorem ae_redirect (H : S44.Q13_transport) (h : S44.P5_3) {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) (u : ℝ) (hu : 0 < u) (huz : u < coordinate a z) :
    ∀ᵐ w ∂signedInputLaw z c, P112.Marks (redirectDisk z a u w) ∧ Reg (redirectGeometry z c a u w) := by
  let v := S44.sideLabel z a u
  have hv : v ∈ Ioo (0 : ℝ) 1 := sideLabel_mem hz hu huz
  have hs := add_pos hz.1 hz.2
  have hz' : ((z.1 + z.2) * v, (z.1 + z.2) * (1 - v)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩
  have K := ae_parent H h hz' c
  rw [← P474.remark_split hz c v] at K
  exact ae_of_ae_map (P474.measurable_remark v).aemeasurable K

/-! ### The child -/

/-- The marked disk of the child number `n`, read from the branch. -/
def kid (a : S07.Side) (u : ℝ) (n : ℕ) (b : CriticalBranch) : MarkedD :=
  (b.exploration.offspring n).elim ((((0, 0, 0), 0), 0) : MarkedD) fun ch =>
    freshMarked ch.disk (S44.cutLabel a (sideLeft (branchPath b) a ch.time) (sidePath (branchPath b) a ch.time) u)

theorem measurable_cutLabel (a : S07.Side) (u : ℝ) : Measurable fun p : ℝ × ℝ => S44.cutLabel a p.1 p.2 u := by
  cases a
  · exact (measurable_fst.sub_const u).div (measurable_fst.sub measurable_snd)
  · exact (measurable_snd.const_sub u).div (measurable_fst.sub measurable_snd)

end CriticalFK.P1030
